module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianKernel
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! # The actual Gaussian integral operator, using the shared Schur construction -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- Literal Gaussian kernel with produced row/column masses and L² operator. -/
def radialGaussianSchur (t : ℝ) (ht : 0 < t) :
    ArithCoh.Archimedean.L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) where
  kernel x y := (radialGaussianKernel t x y : ℂ)
  measurable := (Complex.continuous_ofReal.comp (radialGaussianKernel_joint_continuous t)).measurable
  rowConstant := 1
  columnConstant := 1
  rowConstant_nonneg := zero_le_one
  columnConstant_nonneg := zero_le_one
  row_integrable x := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t x _)]
      using radialGaussianKernel_row_integrable t x
  column_integrable y := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t _ y)]
      using radialGaussianKernel_column_integrable t y
  row_bound x := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t x _)]
    exact (radialGaussianKernel_row_mass ht x).le
  column_bound y := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialGaussianKernel_nonneg t _ y)]
    exact (radialGaussianKernel_column_mass ht y).le

def radialGaussianOperator (t : ℝ) (ht : 0 < t) : RadialL2 →L[ℂ] RadialL2 :=
  (radialGaussianSchur t ht).operator

theorem radialGaussianOperator_ae (t : ℝ) (ht : 0 < t) (u : RadialL2) :
    (radialGaussianOperator t ht u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, (radialGaussianKernel t x y : ℂ) * u y :=
  (radialGaussianSchur t ht).coeFn_toL2 u

theorem radialGaussianOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖radialGaussianOperator t ht‖ ≤ 1 := by
  simpa only [radialGaussianSchur, one_mul, Real.sqrt_one] using
    (radialGaussianSchur t ht).operator_norm_le

end ArithCoh.Jorgenson.Degeneration.Spin
