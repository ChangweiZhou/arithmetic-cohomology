module

public import RequestProject.Jorgenson.ForwardSquareThetaCompletedMellinCore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Draft analytic square spectral-zeta candidate. The positive Dirichlet
identity is a separate producer, so this does not assume spectral agreement. -/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Removable-at-zero normalization for eigenvalues 4*pi^2*|k|^2. -/
def squareRegularizedZeta (s : ℂ) : ℂ :=
  (4 * (Real.pi : ℂ)) ^ (-s) *
    (s * squareCompletedMellin₀ s - 1 - s / (1 - s)) / Complex.Gamma (s + 1)

theorem squareRegularizedZeta_zero : squareRegularizedZeta 0 = -1 := by
  simp [squareRegularizedZeta, Complex.Gamma_one]

theorem squareRegularizedZeta_eq_completed {s : ℂ} (hs : s ≠ 0) :
    squareRegularizedZeta s =
      (4 * (Real.pi : ℂ)) ^ (-s) * squareCompletedMellin s / Complex.Gamma s := by
  rw [squareRegularizedZeta, squareCompletedMellin_eq, Complex.Gamma_add_one s hs]
  have he : s * squareCompletedMellin₀ s - 1 - s / (1 - s) =
      s * (squareCompletedMellin₀ s - 1 / s - 1 / (1 - s)) := by
    rw [mul_sub, mul_sub, mul_one_div_cancel hs, mul_one_div]
  rw [he]
  rw [← mul_assoc, mul_comm ((4 * (Real.pi : ℂ)) ^ (-s)) s, mul_assoc,
    mul_div_mul_left _ _ hs]

theorem squareRegularizedZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ squareRegularizedZeta s := by
  have hp : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpw : DifferentiableAt ℂ (fun z : ℂ => (4 * (Real.pi : ℂ)) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp)
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ => z * squareCompletedMellin₀ z - 1 - z / (1 - z)) s :=
    ((differentiableAt_id.mul (squareCompletedMellin₀_differentiable s)).sub_const 1).sub
      (differentiableAt_id.div (differentiableAt_const 1 |>.sub differentiableAt_id)
        (sub_ne_zero.mpr hs.symm))
  simpa only [squareRegularizedZeta, div_eq_mul_inv] using
    (hpw.mul hnum).mul ((Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const 1)) s)

end ArithCoh.Jorgenson.ForwardThetaGaussian
