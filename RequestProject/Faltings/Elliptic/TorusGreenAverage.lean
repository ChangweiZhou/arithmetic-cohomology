module

public import RequestProject.Faltings.Elliptic.TorusGreen
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Horizontal averages of the torus Green function (row E07, milestone M20b)

For `τ = a + ib` and `0 < t < 1`,
`∫₀¹ g_τ(s + tτ) ds = -π b (t² - t + 1/6)` (`faltingsEllipticTorusGreen_horizontal_average`),
i.e. `-π b B₂(t)` with the second Bernoulli polynomial. Integrating in `t` gives
`∫ g_τ dμ = 0` (`TorusGreenNormalization.lean`), i.e. `c = -log‖η‖` is the normalizing
constant of p. 418.

The proof is Jensen's formula on horizontal lines: by the triple product,
`θ(τ, (1+τ)/2 + u) = (1 - e^{-2πiu}) · E(q²) · ∏(1 - e^{2πiu} q^{2m+2}) · ∏(1 - e^{-2πiu} q^{2m+2})`,
and `∫₀¹ log|1 - a e^{±2πis}| ds = log⁺|a|` (Mathlib's
`circleAverage_log_norm_sub_const_eq_posLog`). On the line `Im u = tb` only the factor
`1 - e^{-2πiu}` has `|a| = e^{2πtb} > 1`; it contributes `2πtb`.
-/

@[expose] public noncomputable section

open Complex Filter Topology MeasureTheory
open scoped Real

namespace ArithCoh.Faltings.Elliptic

open ArithCoh.Jorgenson.ForwardJacobi

/-! ### Jensen on the unit circle -/

theorem faltingsElliptic_norm_exp_two_pi_I (s : ℝ) : ‖cexp (2 * π * I * s)‖ = 1 := by
  rw [show (2 * π * I * s : ℂ) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem faltingsElliptic_norm_exp_neg_two_pi_I (s : ℝ) : ‖cexp (-(2 * π * I * s))‖ = 1 := by
  rw [show (-(2 * π * I * s) : ℂ) = ((-(2 * π * s)) : ℝ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `∫₀¹ log|e^{2πis} - a| ds = log⁺|a|`. -/
theorem faltingsElliptic_integral_log_norm_exp_sub (a : ℂ) :
    ∫ s in (0 : ℝ)..1, Real.log ‖cexp (2 * π * I * s) - a‖ = Real.posLog ‖a‖ := by
  have h := circleAverage_log_norm_sub_const_eq_posLog (a := a)
  rw [Real.circleAverage_def] at h
  have h2 := intervalIntegral.integral_comp_mul_left
    (f := fun θ : ℝ => Real.log ‖circleMap 0 1 θ - a‖) (a := 0) (b := 1)
    (c := 2 * π) (by positivity)
  simp only [mul_zero, mul_one] at h2
  rw [← h, ← h2]
  congr 1
  funext s
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  congr 3
  push_cast
  ring_nf

/-- Substitution `s ↦ 1 - s`: `∫₀¹ G(e^{-2πis}) ds = ∫₀¹ G(e^{2πis}) ds`. -/
theorem faltingsElliptic_integral_exp_neg (G : ℂ → ℝ) :
    ∫ s in (0 : ℝ)..1, G (cexp (-(2 * π * I * s))) = ∫ s in (0 : ℝ)..1, G (cexp (2 * π * I * s)) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun s : ℝ => G (cexp (2 * π * I * s))) 1
  simp only [sub_zero, sub_self] at h
  rw [← h]
  congr 1
  funext s
  congr 1
  push_cast
  rw [show 2 * π * I * (1 - (s : ℂ)) = -(2 * π * I * s) + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

theorem faltingsElliptic_norm_one_sub_mul_exp (a : ℂ) (s : ℝ) :
    ‖1 - a * cexp (2 * π * I * s)‖ = ‖cexp (-(2 * π * I * s)) - a‖ := by
  have he : cexp (2 * π * I * s) * cexp (-(2 * π * I * s)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have : 1 - a * cexp (2 * π * I * s) = cexp (2 * π * I * s) * (cexp (-(2 * π * I * s)) - a) := by
    linear_combination -he
  rw [this, norm_mul, faltingsElliptic_norm_exp_two_pi_I, one_mul]

/-- `∫₀¹ log|1 - a e^{2πis}| ds = log⁺|a|`. -/
theorem faltingsElliptic_integral_log_norm_one_sub (a : ℂ) :
    ∫ s in (0 : ℝ)..1, Real.log ‖1 - a * cexp (2 * π * I * s)‖ = Real.posLog ‖a‖ := by
  simp_rw [faltingsElliptic_norm_one_sub_mul_exp]
  rw [faltingsElliptic_integral_exp_neg (fun w => Real.log ‖w - a‖)]
  exact faltingsElliptic_integral_log_norm_exp_sub a

/-- `∫₀¹ log|1 - a e^{-2πis}| ds = log⁺|a|`. -/
theorem faltingsElliptic_integral_log_norm_one_sub_neg (a : ℂ) :
    ∫ s in (0 : ℝ)..1, Real.log ‖1 - a * cexp (-(2 * π * I * s))‖ = Real.posLog ‖a‖ := by
  rw [faltingsElliptic_integral_exp_neg (fun w => Real.log ‖1 - a * w‖)]
  exact faltingsElliptic_integral_log_norm_one_sub a

/-! ### Jensen for the infinite products -/

/-- `|log|1 - w|| ≤ |w|/(1 - ρ)` for `|w| ≤ ρ < 1`. -/
theorem faltingsElliptic_abs_log_norm_one_sub_le {w : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hw : ‖w‖ ≤ ρ) :
    |Real.log ‖1 - w‖| ≤ ‖w‖ / (1 - ρ) := by
  have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have h2 : ‖1 - w‖ ≤ 1 + ‖w‖ := by
    have := norm_sub_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have hpos : 0 < ‖1 - w‖ := by linarith
  have hρ' : 0 < 1 - ρ := by linarith
  rw [abs_le]
  constructor
  · have hl := Real.one_sub_inv_le_log_of_pos hpos
    have : -(‖w‖ / (1 - ρ)) ≤ 1 - ‖1 - w‖⁻¹ := by
      rw [neg_le, neg_sub, sub_le_iff_le_add, inv_le_comm₀ hpos (by positivity)]
      · have h3 : (‖w‖ / (1 - ρ) + 1)⁻¹ ≤ 1 - ‖w‖ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have : ‖w‖ * ‖w‖ ≤ ‖w‖ * ρ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          field_simp
          nlinarith [norm_nonneg w]
        linarith
    linarith
  · have hl := Real.log_le_sub_one_of_pos hpos
    have : ‖w‖ ≤ ‖w‖ / (1 - ρ) := by
      rw [le_div_iff₀ hρ']
      nlinarith [norm_nonneg w, (norm_nonneg w).trans hw]
    linarith

theorem faltingsElliptic_continuousOn_tprod_circle {a : ℕ → ℂ} (hs : Summable fun m => ‖a m‖)
    {w : ℝ → ℂ} (hw : Continuous w) (hw1 : ∀ s, ‖w s‖ = 1) {K : Set ℝ} (hK : IsCompact K) :
    ContinuousOn (fun s => ∏' m : ℕ, (1 - a m * w s)) K := by
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖-(a n * w x)‖ ≤ ‖a n‖ :=
    Eventually.of_forall fun n x _ => by rw [norm_neg, norm_mul, hw1, mul_one]
  have hP := Summable.hasProdUniformlyOn_nat_one_add (f := fun n x => -(a n * w x)) hK hs hb
    (fun n => by fun_prop)
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hP
  have hc := hP.continuousOn (Eventually.of_forall fun s => by fun_prop).frequently
  refine hc.congr fun x _ => ?_
  simp [sub_eq_add_neg]

/-- `log‖∏(1 + f_m)‖ = Σ log‖1 + f_m‖` (generic normed ring). -/
theorem faltingsElliptic_log_norm_tprod_one_add {R : Type*} [NormedCommRing R] [NormOneClass R]
    [NormMulClass R] [CompleteSpace R] {f : ℕ → R} (hu : Summable fun m => ‖f m‖)
    (hne : ∀ m, 0 < ‖1 + f m‖) :
    Real.log ‖∏' m : ℕ, (1 + f m)‖ = ∑' m : ℕ, Real.log ‖1 + f m‖ := by
  have hm : Multipliable fun m => 1 + f m := _root_.multipliable_one_add_of_summable hu
  have h1 : ‖∏' m : ℕ, (1 + f m)‖ = ∏' m : ℕ, ‖1 + f m‖ := hm.norm_tprod
  rw [h1, ← Real.rexp_tsum_eq_tprod hne hu.summable_log_norm_one_add, Real.log_exp]

/-- `log|∏(1 - a_m w)| = Σ log|1 - a_m w|` for `|w| = 1`, `|a_m| < 1` summable. -/
theorem faltingsElliptic_log_norm_tprod {a : ℕ → ℂ} (hs : Summable fun m => ‖a m‖)
    (ha : ∀ m, ‖a m‖ < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    Real.log ‖∏' m : ℕ, (1 - a m * w)‖ = ∑' m : ℕ, Real.log ‖1 - a m * w‖ := by
  set f : ℕ → ℂ := fun m => -(a m * w) with hf
  have hu : Summable fun m => ‖f m‖ :=
    hs.congr fun m => by rw [hf, norm_neg, norm_mul, hw, mul_one]
  have hne : ∀ m, 0 < ‖1 + f m‖ := fun m => by
    have h1 := norm_sub_norm_le (1 : ℂ) (a m * w)
    rw [norm_one, norm_mul, hw, mul_one] at h1
    have h2 : 1 + f m = 1 - a m * w := by rw [hf, ← sub_eq_add_neg]
    rw [h2]; linarith [ha m]
  have hP : (∏' m : ℕ, (1 - a m * w)) = ∏' m : ℕ, (1 + f m) :=
    tprod_congr fun m => sub_eq_add_neg _ _
  have hS : (∑' m : ℕ, Real.log ‖1 - a m * w‖) = ∑' m : ℕ, Real.log ‖1 + f m‖ :=
    tsum_congr fun m => by rw [sub_eq_add_neg]
  rw [hP, hS]
  exact faltingsElliptic_log_norm_tprod_one_add hu hne

/-- **Jensen for the products**: `∫₀¹ log|∏(1 - a_m e^{2πis})| ds = 0` if `|a_m| ≤ ρ < 1`. -/
theorem faltingsElliptic_integral_log_norm_tprod {a : ℕ → ℂ} {ρ : ℝ} (hρ : ρ < 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) (hs : Summable fun m => ‖a m‖) :
    ∫ s in (0 : ℝ)..1, Real.log ‖∏' m : ℕ, (1 - a m * cexp (2 * π * I * s))‖ = 0 := by
  have hρ' : 0 < 1 - ρ := by linarith
  have ha1 : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt hρ
  simp_rw [faltingsElliptic_log_norm_tprod hs ha1 (faltingsElliptic_norm_exp_two_pi_I _)]
  set F : ℕ → ℝ → ℝ := fun m s => Real.log ‖1 - a m * cexp (2 * π * I * s)‖ with hF
  have hFc : ∀ m, Continuous (F m) := by
    intro m
    refine Continuous.log (by fun_prop) fun s => ?_
    have h1 := norm_sub_norm_le (1 : ℂ) (a m * cexp (2 * π * I * s))
    rw [norm_one, norm_mul, faltingsElliptic_norm_exp_two_pi_I, mul_one] at h1
    have h2 := ha1 m
    intro h; rw [h] at h1; linarith
  have hFb : ∀ m s, ‖F m s‖ ≤ ‖a m‖ / (1 - ρ) := by
    intro m s
    rw [Real.norm_eq_abs]
    show |Real.log ‖1 - a m * cexp (2 * π * I * s)‖| ≤ _
    have hn : ‖a m * cexp (2 * π * I * s)‖ = ‖a m‖ := by
      rw [norm_mul, faltingsElliptic_norm_exp_two_pi_I, mul_one]
    have := faltingsElliptic_abs_log_norm_one_sub_le hρ (w := a m * cexp (2 * π * I * s))
      (by rw [hn]; exact ha m)
    rwa [hn] at this
  have hint : ∀ m, Integrable (F m) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun m =>
    ((hFc m).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsum : Summable fun m => ∫ s, ‖F m s‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun s => norm_nonneg _)
      (fun m => ?_) (hs.div_const (1 - ρ))
    calc ∫ s, ‖F m s‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))
        ≤ ∫ _s, ‖a m‖ / (1 - ρ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          integral_mono (hint m).norm (integrable_const _) (fun s => hFb m s)
      _ = ‖a m‖ / (1 - ρ) := by simp
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_tsum_of_summable_integral_norm hint hsum]
  have h0 : ∀ m, ∫ s, F m s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) = 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le zero_le_one, hF,
      faltingsElliptic_integral_log_norm_one_sub, Real.posLog_eq_zero_iff, abs_norm]
    exact (ha1 m).le
  simp [h0]

theorem faltingsElliptic_tprod_circle_ne_zero {a : ℕ → ℂ} (hs : Summable fun m => ‖a m‖)
    (ha : ∀ m, ‖a m‖ < 1) {w : ℂ} (hw : ‖w‖ = 1) : ∏' m : ℕ, (1 - a m * w) ≠ 0 := by
  have hu : Summable fun m => ‖-(a m * w)‖ :=
    hs.congr fun m => by rw [norm_neg, norm_mul, hw, mul_one]
  have h := _root_.tprod_one_add_ne_zero_of_summable (f := fun m => -(a m * w)) (fun m => by
    have h1 := norm_sub_norm_le (1 : ℂ) (a m * w)
    rw [norm_one, norm_mul, hw, mul_one] at h1
    intro h0
    have h0' : 1 - a m * w = 0 := by rw [sub_eq_add_neg]; exact h0
    rw [h0', norm_zero] at h1
    linarith [ha m]) hu
  have hP : (∏' m : ℕ, (1 - a m * w)) = ∏' m : ℕ, (1 + -(a m * w)) :=
    tprod_congr fun m => sub_eq_add_neg _ _
  rw [hP]; exact h

/-! ### The horizontal average -/

theorem faltingsElliptic_norm_exp_two_pi_I_mul (z : ℂ) :
    ‖cexp (2 * π * I * z)‖ = Real.exp (-2 * π * z.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

theorem faltingsElliptic_norm_jq_sq (τ : ℂ) : ‖jq τ ^ 2‖ = Real.exp (-2 * π * τ.im) := by
  rw [norm_pow, norm_jq, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- `log‖η‖(τ) = (1/4) log b - πb/12 + log|E(q²)|`. -/
theorem faltingsElliptic_log_etaNorm {τ : ℂ} (hτ : 0 < τ.im) :
    Real.log (faltingsEllipticEtaNorm τ) =
      Real.log (τ.im ^ (1 / 4 : ℝ)) - π * τ.im / 12 + Real.log ‖eulerE (jq τ ^ 2)‖ := by
  have hE : eulerE (jq τ ^ 2) ≠ 0 := by
    have := ModularForm.eta_ne_zero hτ
    rw [eta_tau] at this
    exact right_ne_zero_of_mul this
  unfold faltingsEllipticEtaNorm
  rw [eta_tau, norm_mul, Complex.norm_exp,
    Real.log_mul (Real.rpow_pos_of_pos hτ _).ne' (mul_ne_zero (Real.exp_pos _).ne'
      (norm_ne_zero_iff.2 hE)), Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hE),
    Real.log_exp]
  have : (2 * π * I * τ / 24).re = -(π * τ.im / 12) := by
    simp [Complex.mul_re, Complex.div_re]; ring
  rw [this]
  ring

/-- **Horizontal average** (E07, torus form): for `0 < t < 1`,
`∫₀¹ g_τ(s + tτ) ds = -π b (t² - t + 1/6)`. -/
theorem faltingsEllipticTorusGreen_horizontal_average {τ : ℂ} (hτ : 0 < τ.im) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ s in (0 : ℝ)..1, faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) =
      -π * τ.im * (t ^ 2 - t + 1 / 6) := by
  set b := τ.im with hb
  obtain ⟨q2, hq2⟩ : ∃ q : ℂ, q = jq τ ^ 2 := ⟨_, rfl⟩
  set E := eulerE q2 with hE
  set L := Real.log (faltingsEllipticEtaNorm τ) with hL
  set v := cexp (2 * π * I * (t * τ)) with hv
  set c := cexp (-(2 * π * I * (t * τ))) with hc
  have hvn : ‖v‖ = Real.exp (-2 * π * t * b) := by
    rw [hv, faltingsElliptic_norm_exp_two_pi_I_mul]; congr 1; simp [hb]; ring
  have hcn : ‖c‖ = Real.exp (2 * π * t * b) := by
    rw [hc, Complex.norm_exp]; congr 1; simp [Complex.mul_re, hb]; ring
  have hq2n : ‖q2‖ = Real.exp (-2 * π * b) := by rw [hq2]; exact faltingsElliptic_norm_jq_sq τ
  have hq2lt : ‖q2‖ < 1 := by rw [hq2n, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  set aA : ℕ → ℂ := fun m => v * q2 ^ (m + 1) with haA
  set aB : ℕ → ℂ := fun m => c * q2 ^ (m + 1) with haB
  have hgeom : Summable fun m : ℕ => ‖q2‖ ^ (m + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hq2lt)
  have hAs : Summable fun m => ‖aA m‖ :=
    (hgeom.mul_left ‖v‖).congr fun m => by rw [haA, norm_mul, norm_pow]
  have hBs : Summable fun m => ‖aB m‖ :=
    (hgeom.mul_left ‖c‖).congr fun m => by rw [haB, norm_mul, norm_pow]
  have hpow : ∀ m : ℕ, ‖q2‖ ^ (m + 1) ≤ ‖q2‖ := fun m =>
    pow_le_of_le_one (norm_nonneg _) hq2lt.le (by omega)
  have hAle : ∀ m, ‖aA m‖ ≤ ‖q2‖ := by
    intro m
    rw [haA, norm_mul, norm_pow, hvn]
    have : Real.exp (-2 * π * t * b) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Real.pi_pos; have := mul_pos ht0 hτ; nlinarith
    calc Real.exp (-2 * π * t * b) * ‖q2‖ ^ (m + 1) ≤ 1 * ‖q2‖ := by
          gcongr; exact hpow m
      _ = ‖q2‖ := one_mul _
  set ρB := Real.exp (2 * π * t * b) * ‖q2‖ with hρB
  have hρB1 : ρB < 1 := by
    rw [hρB, hq2n, ← Real.exp_add, Real.exp_lt_one_iff]; have := Real.pi_pos
    have : 0 < (1 - t) * b := mul_pos (by linarith) hτ
    nlinarith
  have hBle : ∀ m, ‖aB m‖ ≤ ρB := by
    intro m
    rw [haB, norm_mul, norm_pow, hcn, hρB]
    exact mul_le_mul_of_nonneg_left (hpow m) (Real.exp_pos _).le
  have hc1 : 1 < ‖c‖ := by rw [hcn, Real.one_lt_exp_iff]; have := Real.pi_pos; positivity
  -- the pointwise decomposition
  have hdec : ∀ s : ℝ, faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) =
      (Real.log (b ^ (1 / 4 : ℝ)) - π * (t * b + b / 2) ^ 2 / b + Real.log ‖E‖ - L) +
        Real.log ‖1 - c * cexp (-(2 * π * I * s))‖ +
        Real.log ‖∏' m : ℕ, (1 - aA m * cexp (2 * π * I * s))‖ +
        Real.log ‖∏' m : ℕ, (1 - aB m * cexp (-(2 * π * I * s)))‖ := by
    intro s
    set u : ℂ := (s : ℂ) + t * τ with hu
    have hlat : ∀ j k : ℤ, u ≠ j + k * τ := by
      intro j k h
      have him := congrArg Complex.im h
      simp only [hu, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_add, Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero] at him
      have htk : t = k := mul_right_cancel₀ hτ.ne' (by linarith)
      have h0 : (0 : ℝ) < k := htk ▸ ht0
      have h1 : (k : ℝ) < 1 := htk ▸ ht1
      have : (0 : ℤ) < k := by exact_mod_cast h0
      have : k < (1 : ℤ) := by exact_mod_cast h1
      omega
    have hθ : jacobiTheta₂ (u + (1 + τ) / 2) τ ≠ 0 := by
      rw [add_comm]; exact faltingsElliptic_theta_odd_ne_zero hτ hlat
    have hfac := faltingsElliptic_theta_odd_factor hτ u
    have h1 : 1 - cexp (-(2 * π * I * u)) = 1 - c * cexp (-(2 * π * I * s)) := by
      rw [hc, ← Complex.exp_add, hu]; congr 2; ring
    have h2 : (∏' m : ℕ, (1 + (-cexp (2 * π * I * u)) * (jq τ ^ 2) ^ (m + 1))) =
        ∏' m : ℕ, (1 - aA m * cexp (2 * π * I * s)) := by
      refine tprod_congr fun m => ?_
      rw [haA, hv, hq2, hu, mul_add, Complex.exp_add]; ring
    have h3 : (∏' m : ℕ, (1 + (-cexp (-(2 * π * I * u))) * (jq τ ^ 2) ^ (m + 1))) =
        ∏' m : ℕ, (1 - aB m * cexp (-(2 * π * I * s))) := by
      refine tprod_congr fun m => ?_
      rw [haB, hc, hq2, hu, show -(2 * π * I * ((s : ℂ) + t * τ)) =
        -(2 * π * I * s) + -(2 * π * I * (t * τ)) by ring, Complex.exp_add]; ring
    unfold faltingsEllipticOddCofactor at hfac
    rw [h1, h2, h3, ← hq2] at hfac
    have hθ' : jacobiTheta₂ ((1 + τ) / 2 + u) τ ≠ 0 := by rwa [add_comm]
    rw [hfac] at hθ'
    have hx1 : 1 - c * cexp (-(2 * π * I * s)) ≠ 0 := left_ne_zero_of_mul hθ'
    have hrest := right_ne_zero_of_mul hθ'
    have hx4 : (∏' m : ℕ, (1 - aB m * cexp (-(2 * π * I * s)))) ≠ 0 := right_ne_zero_of_mul hrest
    have hrest2 := left_ne_zero_of_mul hrest
    have hx3 : (∏' m : ℕ, (1 - aA m * cexp (2 * π * I * s))) ≠ 0 := right_ne_zero_of_mul hrest2
    have hx2 : E ≠ 0 := left_ne_zero_of_mul hrest2
    unfold faltingsEllipticTorusGreen
    rw [faltingsElliptic_log_thetaNorm_eq hτ hθ, add_comm u, hfac]
    have him : ((1 + τ) / 2 + u).im = t * b + b / 2 := by
      simp only [hu, hb, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, zero_add, zero_mul]
      ring
    rw [show (1 + τ) / 2 + u = u + (1 + τ) / 2 by ring] at him
    rw [show (1 + τ) / 2 + u = u + (1 + τ) / 2 by ring, him, norm_mul, norm_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.2 hx1) (mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 hx2)
        (norm_ne_zero_iff.2 hx3)) (norm_ne_zero_iff.2 hx4)),
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hx2) (norm_ne_zero_iff.2 hx3))
        (norm_ne_zero_iff.2 hx4),
      Real.log_mul (norm_ne_zero_iff.2 hx2) (norm_ne_zero_iff.2 hx3)]
    ring
  simp_rw [hdec]
  -- integrability of the pieces
  have hf1c : Continuous fun s : ℝ => Real.log ‖1 - c * cexp (-(2 * π * I * s))‖ := by
    refine Continuous.log (by fun_prop) fun s h => ?_
    have h1 := norm_sub_norm_le (c * cexp (-(2 * π * I * s))) 1
    rw [norm_one, norm_mul, faltingsElliptic_norm_exp_neg_two_pi_I, mul_one, norm_sub_rev, h]
      at h1
    linarith
  have hprodc : ∀ {a : ℕ → ℂ} {ρ : ℝ}, ρ < 1 → (∀ m, ‖a m‖ ≤ ρ) → Summable (fun m => ‖a m‖) →
      ∀ {w : ℝ → ℂ}, Continuous w → (∀ s, ‖w s‖ = 1) →
      IntervalIntegrable (fun s : ℝ => Real.log ‖∏' m : ℕ, (1 - a m * w s)‖) volume 0 1 := by
    intro a ρ hρ ha hs w hw hw1
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.log ((faltingsElliptic_continuousOn_tprod_circle hs hw hw1
      isCompact_uIcc).norm) fun s _ => norm_ne_zero_iff.2
        (faltingsElliptic_tprod_circle_ne_zero hs (fun m => (ha m).trans_lt hρ) (hw1 s))
  have hf2' := hprodc hq2lt hAle hAs (w := fun s : ℝ => cexp (2 * π * I * s)) (by fun_prop)
    faltingsElliptic_norm_exp_two_pi_I
  have hf3' := hprodc hρB1 hBle hBs (w := fun s : ℝ => cexp (-(2 * π * I * s))) (by fun_prop)
    faltingsElliptic_norm_exp_neg_two_pi_I
  have hf2 : IntervalIntegrable (fun s : ℝ =>
      Real.log ‖∏' m : ℕ, (1 - aA m * cexp (2 * π * I * s))‖) volume 0 1 := hf2'
  have hf3 : IntervalIntegrable (fun s : ℝ =>
      Real.log ‖∏' m : ℕ, (1 - aB m * cexp (-(2 * π * I * s)))‖) volume 0 1 := hf3'
  have hK : IntervalIntegrable (fun _ : ℝ =>
      Real.log (b ^ (1 / 4 : ℝ)) - π * (t * b + b / 2) ^ 2 / b + Real.log ‖E‖ - L) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add ((hK.add (hf1c.intervalIntegrable 0 1)).add hf2) hf3,
    intervalIntegral.integral_add (hK.add (hf1c.intervalIntegrable 0 1)) hf2,
    intervalIntegral.integral_add hK (hf1c.intervalIntegrable 0 1),
    intervalIntegral.integral_const, faltingsElliptic_integral_log_norm_one_sub_neg,
    faltingsElliptic_integral_log_norm_tprod hq2lt hAle hAs,
    faltingsElliptic_integral_exp_neg (fun w => Real.log ‖∏' m : ℕ, (1 - aB m * w)‖),
    faltingsElliptic_integral_log_norm_tprod hρB1 hBle hBs,
    Real.posLog_eq_log (by rw [abs_norm]; exact hc1.le), hcn, Real.log_exp, hL,
    faltingsElliptic_log_etaNorm hτ]
  rw [hE, hq2]
  simp only [sub_zero, smul_eq_mul, one_mul]
  field_simp
  ring

end ArithCoh.Faltings.Elliptic
