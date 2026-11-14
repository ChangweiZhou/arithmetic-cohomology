module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianKernel
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Joint measurable and uniform pointwise free Gaussian envelopes -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianKernel_spaceTime_measurable :
    Measurable (fun v : ℝ × ℝ × ℝ => radialGaussianKernel v.1 v.2.1 v.2.2) := by
  unfold radialGaussianKernel ProbabilityTheory.gaussianPDFReal radialGaussianVariance
  fun_prop

theorem radialGaussianKernel_le_inv_sqrt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    radialGaussianKernel t x y ≤ (Real.sqrt t)⁻¹ := by
  rw [radialGaussianKernel_formula ht]
  have hp : 0 ≤ 4 * Real.pi * t := by positivity
  have hpt : t ≤ 4 * Real.pi * t := by nlinarith [Real.pi_gt_three]
  have hs := Real.sqrt_le_sqrt hpt
  have hexp : Real.exp (-(y - x) ^ 2 / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ ≤ _ := inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr ht) |>.mpr hs

end ArithCoh.Jorgenson.Degeneration.Spin
