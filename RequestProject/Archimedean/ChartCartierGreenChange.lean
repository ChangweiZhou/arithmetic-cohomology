import RequestProject.Archimedean.ChartCartierGreenWeight
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Changing the literal Cartier equation in the Green coefficient

Uncompiled source. A product equation changes the original divided difference
by its actual multiplier, also at the pole. The resulting coefficient identity
is proved for the defined regularized Green weights, rather than required as
an abstract metric compatibility premise. The actual sheaf-frame attachment
is separate.
-/

noncomputable section
namespace ArithCoh.Archimedean

/-- The pole value uses the genuine derivative product rule. -/
theorem chartCartier_dslope_mul_of_zero
    {f u : ℂ → ℂ} {a : ℂ} (hf : DifferentiableAt ℂ f a)
    (hu : DifferentiableAt ℂ u a) (hzero : f a = 0) (z : ℂ) :
    dslope (fun w => u w * f w) a z = u z * dslope f a z := by
  by_cases hz : z = a
  · subst z
    simp only [dslope_same, deriv_fun_mul hu hf, hzero, mul_zero, zero_add]
  · simp only [dslope_of_ne _ hz, slope_def_field, hzero, mul_zero, sub_zero]
    exact mul_div_assoc _ _ _

/-- The actual positive coefficient has the required reciprocal multiplier,
with the value at the pole included in the same identity. -/
theorem chartCartierGreenNormCoefficient_change
    (r : ℂ → ℂ) {f u : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f a) (hu : DifferentiableAt ℂ u a)
    (hzero : f a = 0) (z : ℂ) :
    chartCartierGreenNormCoefficient r (dslope (fun w => u w * f w) a) z =
      chartCartierGreenNormCoefficient r (dslope f a) z / ‖u z‖ := by
  simp only [chartCartierGreenNormCoefficient,
    chartCartier_dslope_mul_of_zero hf hu hzero z, norm_mul, div_div]
  rw [mul_comm ‖u z‖]

/-- Literal squared metric coefficient covariance. -/
theorem chartCartierGreenWeight_change
    (r : ℂ → ℂ) {f u : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f a) (hu : DifferentiableAt ℂ u a)
    (hzero : f a = 0) (z : ℂ) :
    chartCartierGreenWeight r (dslope (fun w => u w * f w) a) z =
      chartCartierGreenWeight r (dslope f a) z / Complex.normSq (u z) := by
  simp only [chartCartierGreenWeight,
    chartCartier_dslope_mul_of_zero hf hu hzero z, Complex.normSq_mul, div_div]
  rw [mul_comm (Complex.normSq (u z))]

end ArithCoh.Archimedean
