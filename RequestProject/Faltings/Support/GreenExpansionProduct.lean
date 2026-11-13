module

public import RequestProject.Faltings.Elliptic.TorusGreenAverage

/-!
# The product form of the genus-one Green function (row E07 support)

For `τ = a + ib` and `z = s + tτ` with `0 ≤ t < 1`, `z ∉ ⟨1, τ⟩`, writing `W = e^{2πiz}` and
`q = e^{2πiτ}`:

`g_τ(z) = -πb(t² - t + 1/6) + log|1 - W| + Σ_{j≥0} log|1 - W q^{j+1}| + Σ_{j≥0} log|1 - W⁻¹ q^{j+1}|`

(`faltingsGreen_torusGreen_eq_log_series`). This is the pointwise decomposition used in the proof of
`faltingsEllipticTorusGreen_horizontal_average`, extended to `t = 0`, with the logarithms of the
products expanded as series.
-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Real

namespace ArithCoh.Faltings.Support

open ArithCoh.Faltings.Elliptic ArithCoh.Jorgenson.ForwardJacobi

theorem faltingsGreen_jq_sq (τ : ℂ) : jq τ ^ 2 = cexp (2 * π * I * τ) := by
  rw [jq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **Product form of `g_τ`**, as a sum of logarithms. -/
theorem faltingsGreen_torusGreen_eq_log_series {τ : ℂ} (hτ : 0 < τ.im) {s t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hlat : ∀ j k : ℤ, (s : ℂ) + t * τ ≠ j + k * τ) :
    faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) =
      -π * τ.im * (t ^ 2 - t + 1 / 6) + Real.log ‖1 - cexp (2 * π * I * ((s : ℂ) + t * τ))‖ +
        ∑' j : ℕ, Real.log ‖1 - cexp (2 * π * I * ((s : ℂ) + t * τ)) *
          cexp (2 * π * I * τ) ^ (j + 1)‖ +
        ∑' j : ℕ, Real.log ‖1 - cexp (-(2 * π * I * ((s : ℂ) + t * τ))) *
          cexp (2 * π * I * τ) ^ (j + 1)‖ := by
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
  have hAlt : ∀ m, ‖aA m‖ < 1 := by
    intro m
    rw [haA, norm_mul, norm_pow, hvn]
    have : Real.exp (-2 * π * t * b) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Real.pi_pos; have := mul_nonneg ht0 hτ.le; nlinarith
    calc Real.exp (-2 * π * t * b) * ‖q2‖ ^ (m + 1) ≤ 1 * ‖q2‖ := by
          gcongr; exact hpow m
      _ < 1 := by rw [one_mul]; exact hq2lt
  set ρB := Real.exp (2 * π * t * b) * ‖q2‖ with hρB
  have hρB1 : ρB < 1 := by
    rw [hρB, hq2n, ← Real.exp_add, Real.exp_lt_one_iff]; have := Real.pi_pos
    have : 0 < (1 - t) * b := mul_pos (by linarith) hτ
    nlinarith
  have hBlt : ∀ m, ‖aB m‖ < 1 := by
    intro m
    rw [haB, norm_mul, norm_pow, hcn]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hpow m) (Real.exp_pos _).le) hρB1
  set u : ℂ := (s : ℂ) + t * τ with hu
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
  have hdec : faltingsEllipticTorusGreen τ u =
      (Real.log (b ^ (1 / 4 : ℝ)) - π * (t * b + b / 2) ^ 2 / b + Real.log ‖E‖ - L) +
        Real.log ‖1 - c * cexp (-(2 * π * I * s))‖ +
        Real.log ‖∏' m : ℕ, (1 - aA m * cexp (2 * π * I * s))‖ +
        Real.log ‖∏' m : ℕ, (1 - aB m * cexp (-(2 * π * I * s)))‖ := by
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
  rw [hdec, faltingsElliptic_log_norm_tprod hAs hAlt (faltingsElliptic_norm_exp_two_pi_I s),
    faltingsElliptic_log_norm_tprod hBs hBlt (faltingsElliptic_norm_exp_neg_two_pi_I s), hL,
    faltingsElliptic_log_etaNorm hτ, ← hq2, ← hE]
  -- the first factor
  set W := cexp (2 * π * I * u) with hW
  have hcW : c * cexp (-(2 * π * I * s)) = W⁻¹ := by
    rw [hc, hW, ← Complex.exp_add, ← Complex.exp_neg, hu]; congr 1; ring
  have hWn : ‖W‖ = Real.exp (-2 * π * t * b) := by
    rw [hW, faltingsElliptic_norm_exp_two_pi_I_mul]; congr 1; simp [hu, hb]; ring
  have hW0 : W ≠ 0 := Complex.exp_ne_zero _
  have hfirst : Real.log ‖1 - c * cexp (-(2 * π * I * s))‖ = 2 * π * t * b + Real.log ‖1 - W‖ := by
    rw [hcW, show (1 : ℂ) - W⁻¹ = -W⁻¹ * (1 - W) by field_simp; ring, norm_mul, norm_neg,
      norm_inv, hWn]
    have h1W : 1 - W ≠ 0 := by
      intro h; apply hx1; rw [hcW, show W = 1 by linear_combination -h]; simp
    rw [Real.log_mul (by positivity) (norm_ne_zero_iff.2 h1W), Real.log_inv, Real.log_exp]
    ring
  rw [hfirst]
  have hA' : ∀ m : ℕ, aA m * cexp (2 * π * I * s) = W * cexp (2 * π * I * τ) ^ (m + 1) := by
    intro m
    simp only [haA, hv, hW, hu, hq2, faltingsGreen_jq_sq, mul_add, Complex.exp_add]
    ring
  have hB' : ∀ m : ℕ, aB m * cexp (-(2 * π * I * s)) = W⁻¹ * cexp (2 * π * I * τ) ^ (m + 1) := by
    intro m
    rw [← hcW, haB, hq2, faltingsGreen_jq_sq]; ring
  simp_rw [hA', hB', hW, ← Complex.exp_neg]
  have hbne : b ≠ 0 := hτ.ne'
  rw [show π * (t * b + b / 2) ^ 2 / b = π * b * (t + 1 / 2) ^ 2 by field_simp]
  ring

end ArithCoh.Faltings.Support
