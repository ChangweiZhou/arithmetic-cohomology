module

public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds

/-! Literal Volterra powers and their pointwise sum preserve source and
target zero sets. No convergence premise is needed for a series of zeros. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (E : ℝ → X → X → ℂ)

theorem measureHeatLeftResidual_source_zero (y : X)
    (hE : ∀ t x, E t x y = 0) (n : ℕ) (t : ℝ) (x : X) :
    measureHeatLeftResidual μ E n t x y = 0 := by
  induction n generalizing t x with
  | zero => exact hE t x
  | succ n ih => simp only [measureHeatLeftResidual, measureHeatConvolution, spatialKernelCompose, ih, mul_zero, integral_zero]

theorem measureHeatLeftResidual_target_zero (x : X)
    (hE : ∀ t y, E t x y = 0) (n : ℕ) (t : ℝ) (y : X) :
    measureHeatLeftResidual μ E n t x y = 0 := by
  cases n with
  | zero => exact hE t y
  | succ n => simp only [measureHeatLeftResidual, measureHeatConvolution, spatialKernelCompose, hE, zero_mul, integral_zero]

theorem measureHeatResidualSum_source_zero (y : X)
    (hE : ∀ t x, E t x y = 0) (t : ℝ) (x : X) :
    measureHeatResidualSum μ E t x y = 0 := by
  simp only [measureHeatResidualSum, measureHeatLeftSignedResidual,
    measureHeatLeftResidual_source_zero μ E y hE, mul_zero, tsum_zero]

theorem measureHeatResidualSum_target_zero (x : X)
    (hE : ∀ t y, E t x y = 0) (t : ℝ) (y : X) :
    measureHeatResidualSum μ E t x y = 0 := by
  simp only [measureHeatResidualSum, measureHeatLeftSignedResidual,
    measureHeatLeftResidual_target_zero μ E x hE, mul_zero, tsum_zero]

end ArithCoh.Archimedean
