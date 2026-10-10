module

public import RequestProject.Archimedean.HeatKernelResidualSeriesConvolution

/-! The genuine left Volterra resolvent identity, obtained by absolutely
convergent space-time integration and the signed recurrence. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem measureHeatConvolution_signedResidual (E : ℝ → X → X → ℂ)
    (n : ℕ) (t : ℝ) (x y : X) :
    measureHeatConvolution μ E (measureHeatLeftSignedResidual μ E n) t x y =
      -measureHeatLeftSignedResidual μ E (n + 1) t x y := by
  have hscalar : measureHeatConvolution μ E (measureHeatLeftSignedResidual μ E n) t x y =
      (-1 : ℂ) ^ n * measureHeatConvolution μ E (measureHeatLeftResidual μ E n) t x y := by
    simp only [measureHeatLeftSignedResidual, measureHeatConvolution, spatialKernelCompose]
    simp_rw [mul_left_comm _ ((-1 : ℂ) ^ n), integral_const_mul]
  rw [hscalar]
  simp only [measureHeatLeftSignedResidual, measureHeatLeftResidual, pow_succ]
  ring

theorem measureHeatResidualSum_eq_sub
    {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    measureHeatResidualSum μ E t x y = E t x y -
      measureHeatConvolution μ E (measureHeatResidualSum μ E) t x y := by
  have hs := summable_measureHeatLeftSignedResidual μ hC hE ht htT hsmall x y
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hzero : measureHeatLeftSignedResidual μ E 0 t x y = E t x y := by
    simp only [measureHeatLeftSignedResidual, measureHeatLeftResidual, pow_zero, one_mul]
  simp only [Finset.sum_range_one, hzero] at hsplit
  rw [measureHeatConvolution_residualSum μ hC hE ht htT hsmall x y]
  simp_rw [measureHeatConvolution_signedResidual, tsum_neg]
  change (∑' n : ℕ, measureHeatLeftSignedResidual μ E n t x y) = _
  simpa only [sub_neg_eq_add] using hsplit.symm

theorem measureHeatResidualSum_equation
    {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    measureHeatResidualSum μ E t x y +
      measureHeatConvolution μ E (measureHeatResidualSum μ E) t x y = E t x y := by
  exact (eq_sub_iff_add_eq).mp
    (measureHeatResidualSum_eq_sub μ hC hE ht htT hsmall x y)

end ArithCoh.Archimedean
