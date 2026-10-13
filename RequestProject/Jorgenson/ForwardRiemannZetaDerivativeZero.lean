module

public import RequestProject.Jorgenson.ForwardRiemannZetaZeroRegularization

/-! Uncompiled scalar derivative prerequisite for the genuine Kronecker endpoint.
All functions below are the existing Riemann zeta and Gamma functions. -/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardRiemannZetaScalar

theorem hasDerivAt_gammaReal_two :
    HasDerivAt Gammaℝ
      (-((Real.eulerMascheroniConstant : ℂ) + Complex.log (Real.pi : ℂ)) /
        (2 * (Real.pi : ℂ))) 2 := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ)⁻¹ * Complex.log (Real.pi : ℂ) * (-1 / 2)) 2 := by
    convert (((hasDerivAt_id (2 : ℂ)).neg.div_const 2).const_cpow
      (c := (Real.pi : ℂ)) (Or.inl hp)) using 1 <;> norm_num [cpow_neg_one]
  have hg : HasDerivAt (fun s : ℂ => Gamma (s / 2))
      (-(Real.eulerMascheroniConstant : ℂ) / 2) 2 := by
    have hGamma : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) ((2 : ℂ) / 2) := by
      simpa only [div_self (by norm_num : (2 : ℂ) ≠ 0)] using Complex.hasDerivAt_Gamma_one
    convert hGamma.comp (h := fun s : ℂ => s / 2) (2 : ℂ)
      ((hasDerivAt_id (2 : ℂ)).div_const 2) using 1 <;> norm_num <;> ring
  change HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2)) _ 2
  apply (hf.mul hg).congr_deriv
  norm_num [cpow_neg_one]
  field_simp
  <;> ring

theorem log_four_pi_add_log_pi :
    Complex.log (4 * (Real.pi : ℂ)) + Complex.log (Real.pi : ℂ) =
      2 * Complex.log (2 * (Real.pi : ℂ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4 : Complex.log (4 * (Real.pi : ℂ)) =
      (Real.log (4 : ℝ) : ℂ) + Complex.log (Real.pi : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 4) hp
  have h2 : Complex.log (2 * (Real.pi : ℂ)) =
      (Real.log (2 : ℝ) : ℂ) + Complex.log (Real.pi : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) hp
  have hlog4 : (Real.log (4 : ℝ) : ℂ) = 2 * (Real.log (2 : ℝ) : ℂ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h4, h2, hlog4]
  ring

/-- The actual scalar zeta derivative at zero; no regularized constant is supplied. -/
theorem hasDerivAt_riemannZeta_zero :
    HasDerivAt riemannZeta (-Complex.log (2 * (Real.pi : ℂ)) / 2) 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrec : HasDerivAt (fun s : ℂ => 1 / (1 - s)) 1 0 := by
    convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div
      ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by norm_num) using 1 <;> norm_num
  have ha := (differentiable_completedZeta₀ (0 : ℂ)).hasDerivAt.sub hrec
  have hn : HasDerivAt
      (fun s : ℂ => s * (completedRiemannZeta₀ s - 1 / (1 - s)) - 1)
      (completedRiemannZeta₀ 0 - 1) 0 := by
    simpa only [Pi.mul_apply, Pi.sub_apply, id_eq, one_mul, zero_mul,
      add_zero, sub_zero, div_one] using
      ((hasDerivAt_id (0 : ℂ)).mul ha).sub_const 1
  have hd : HasDerivAt (fun s : ℂ => 2 * (Real.pi : ℂ) * Gammaℝ (s + 2))
      (-((Real.eulerMascheroniConstant : ℂ) + Complex.log (Real.pi : ℂ))) 0 := by
    have hGamma : HasDerivAt Gammaℝ
        (-((Real.eulerMascheroniConstant : ℂ) + Complex.log (Real.pi : ℂ)) /
          (2 * (Real.pi : ℂ))) ((0 : ℂ) + 2) := by
      simpa only [zero_add] using hasDerivAt_gammaReal_two
    have h := (hGamma.comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).add_const 2)).const_mul (2 * (Real.pi : ℂ))
    convert h using 1 <;> field_simp <;> ring
  have hne : 2 * (Real.pi : ℂ) * Gammaℝ ((0 : ℂ) + 2) ≠ 0 := by
    rw [zero_add, gammaReal_two]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp) (inv_ne_zero hp)
  rw [show riemannZeta = (fun s : ℂ =>
      (s * (completedRiemannZeta₀ s - 1 / (1 - s)) - 1) /
        (2 * (Real.pi : ℂ) * Gammaℝ (s + 2))) from funext riemannZeta_zero_regularization]
  apply (hn.div hd hne).congr_deriv
  simp only [zero_add, zero_mul, zero_sub, gammaReal_two,
    completedRiemannZeta_zero_regular_value]
  have hlog : Complex.log (2 * (Real.pi : ℂ)) =
      (Complex.log (4 * (Real.pi : ℂ)) + Complex.log (Real.pi : ℂ)) / 2 := by
    rw [log_four_pi_add_log_pi]
    ring
  rw [hlog]
  field_simp
  <;> ring

end ArithCoh.Jorgenson.ForwardRiemannZetaScalar
