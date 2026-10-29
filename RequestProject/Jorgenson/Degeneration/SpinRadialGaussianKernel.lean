module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The explicit one-dimensional Gaussian for the free radial operator

The variance is 2t, so the differential normalization is -d²/dr². These are actual
pointwise density and mass facts; the heat equation/operator identification is
proved separately rather than embedded as a field in a kernel structure.
-/
@[expose] public noncomputable section
open MeasureTheory
open scoped NNReal
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianVariance (t : ℝ) : ℝ≥0 := (2 * t).toNNReal

def radialGaussianKernel (t x y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal x (radialGaussianVariance t) y

theorem radialGaussianVariance_ne_zero {t : ℝ} (ht : 0 < t) : radialGaussianVariance t ≠ 0 := by
  exact (Real.toNNReal_pos.mpr (mul_pos (by norm_num) ht)).ne'

theorem radialGaussianKernel_formula {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    radialGaussianKernel t x y = (Real.sqrt (4 * Real.pi * t))⁻¹ *
      Real.exp (-(y - x) ^ 2 / (4 * t)) := by
  simp only [radialGaussianKernel, ProbabilityTheory.gaussianPDFReal, radialGaussianVariance,
    Real.coe_toNNReal (2 * t) (mul_pos (by norm_num : (0 : ℝ) < 2) ht).le]
  congr 2 <;> ring

theorem radialGaussianKernel_nonneg (t x y : ℝ) : 0 ≤ radialGaussianKernel t x y :=
  ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

theorem radialGaussianKernel_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < radialGaussianKernel t x y :=
  ProbabilityTheory.gaussianPDFReal_pos _ _ _ (radialGaussianVariance_ne_zero ht)

theorem radialGaussianKernel_symm (t x y : ℝ) :
    radialGaussianKernel t x y = radialGaussianKernel t y x := by
  unfold radialGaussianKernel ProbabilityTheory.gaussianPDFReal
  rw [sub_sq_comm y x]

theorem radialGaussianKernel_row_integrable (t x : ℝ) : Integrable (radialGaussianKernel t x) :=
  ProbabilityTheory.integrable_gaussianPDFReal _ _

theorem radialGaussianKernel_column_integrable (t y : ℝ) :
    Integrable (fun x => radialGaussianKernel t x y) := by
  have he : (fun x => radialGaussianKernel t x y) = radialGaussianKernel t y :=
    funext (fun x => radialGaussianKernel_symm t x y)
  rw [he]
  exact radialGaussianKernel_row_integrable t y

theorem radialGaussianKernel_row_mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, radialGaussianKernel t x y) = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (radialGaussianVariance_ne_zero ht)

theorem radialGaussianKernel_column_mass {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x, radialGaussianKernel t x y) = 1 := by
  simp_rw [radialGaussianKernel_symm t _ y]
  exact radialGaussianKernel_row_mass ht y

theorem radialGaussianKernel_joint_continuous (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => radialGaussianKernel t p.1 p.2) := by
  unfold radialGaussianKernel ProbabilityTheory.gaussianPDFReal
  exact continuous_const.mul (Real.continuous_exp.comp
    ((((continuous_snd.sub continuous_fst).pow 2).neg).div_const _))

end ArithCoh.Jorgenson.Degeneration.Spin
