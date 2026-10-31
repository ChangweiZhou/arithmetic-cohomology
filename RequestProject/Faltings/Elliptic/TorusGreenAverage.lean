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
  ring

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
  have hP : (∏' m : ℕ, (1 - a m * w)) = ∏' m : ℕ, (1 + f m) := by
    congr 1; funext m; rw [hf, ← sub_eq_add_neg]
  have hS : (∑' m : ℕ, Real.log ‖1 - a m * w‖) = ∑' m : ℕ, Real.log ‖1 + f m‖ := by
    congr 1; funext m; rw [hf, ← sub_eq_add_neg]
  rw [hP, hS, Multipliable.norm_tprod (multipliable_one_add_of_summable hu),
    ← Real.rexp_tsum_eq_tprod hne hu.summable_log_norm_one_add, Real.log_exp]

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
    rw [Real.norm_eq_abs, hF]
    refine faltingsElliptic_abs_log_norm_one_sub_le hρ ?_
    rw [norm_mul, faltingsElliptic_norm_exp_two_pi_I, mul_one]; exact ha m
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

end ArithCoh.Faltings.Elliptic
