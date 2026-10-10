module

public import RequestProject.Archimedean.HeatKernelParametrixRemainder
public import RequestProject.Archimedean.HeatKernelResidualSeriesConvolution

/-! The literal correction series is convolution with the residual resolvent.
Both integral/series exchanges follow from the proved absolute profiles. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem parametrix_spatial_residual_tsum
    {K E : ℝ → X → X → ℂ} {B C T t s : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hs : s ∈ Ioo 0 t)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    spatialKernelCompose μ (K (t - s)) (measureHeatResidualSum μ E s) x y =
      ∑' n : ℕ, spatialKernelCompose μ (K (t - s))
        (measureHeatLeftSignedResidual μ E n s) x y := by
  have hsmall_s : 2 * Real.pi * C * Real.sqrt s < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2.le)
      (by positivity)) hsmall
  have hi (n : ℕ) := integrable_measureHeatConvolution_spatial μ hK
    (envelope_measureHeatLeftSignedResidual μ hC hE n) htT hs x y
  have hsum : Summable (fun n : ℕ => ∫ z,
      ‖K (t - s) x z * measureHeatLeftSignedResidual μ E n s z y‖ ∂μ) := by
    apply Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun z => norm_nonneg _))
      (fun n => integral_norm_measureHeatSpatialTimeProduct_le μ hK
        (envelope_measureHeatLeftSignedResidual μ hC hE n) ht htT hs x y)
    simpa only [mul_assoc] using
      (summable_heatResidualProfile hC hsmall_s).mul_left ((2 / t) * B)
  have hh := integral_tsum_of_summable_integral_norm hi hsum
  simpa only [spatialKernelCompose, measureHeatResidualSum, tsum_mul_left] using hh.symm

theorem integral_norm_parametrix_time_le
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (n : ℕ) (x y : X) :
    (∫ s in Ioo 0 t, ‖spatialKernelCompose μ (K (t - s))
      (measureHeatLeftSignedResidual μ E n s) x y‖) ≤
        (4 * B * C / Real.sqrt t) * (2 * Real.pi * C * Real.sqrt t) ^ n := by
  have hn := envelope_measureHeatLeftSignedResidual μ hC hE n
  have hp := integrableOn_constant_heatResidualProfile hB hC ht n
  have hi := integrableOn_measureHeatConvolution_time μ hK hn ht htT hp x y
  calc
    _ ≤ ∫ s in Ioo 0 t, (2 / t) * (B * heatResidualProfile C n s) := by
      apply integral_mono_ae hi.norm (hp.const_mul _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo
        (fun s hs => norm_measureHeatSpatialTimeIntegrand_le μ hK hn ht htT hs x y)
    _ = (2 / t) * ∫ s in Ioo 0 t, B * heatResidualProfile C n s := integral_const_mul _ _
    _ ≤ (2 / t) * ((2 * B * C * Real.sqrt t) *
        (2 * Real.pi * C * Real.sqrt t) ^ n) :=
      mul_le_mul_of_nonneg_left (integral_constant_heatResidualProfile_le hB hC ht n)
        (by positivity)
    _ = (4 * B * C) * (Real.sqrt t / t) *
        (2 * Real.pi * C * Real.sqrt t) ^ n := by ring
    _ = _ := by rw [Real.sqrt_div_self]; ring

theorem measureHeatConvolution_parametrixResidualSum
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    measureHeatConvolution μ K (measureHeatResidualSum μ E) t x y =
      ∑' n : ℕ, measureHeatParametrixTerm μ K E n t x y := by
  have hi (n : ℕ) := integrableOn_measureHeatConvolution_time μ hK
    (envelope_measureHeatLeftSignedResidual μ hC hE n) ht htT
    (integrableOn_constant_heatResidualProfile hB hC ht n) x y
  have hs : Summable (fun n : ℕ => ∫ s in Ioo 0 t,
      ‖spatialKernelCompose μ (K (t - s))
        (measureHeatLeftSignedResidual μ E n s) x y‖) := by
    apply Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun s => norm_nonneg _))
      (fun n => integral_norm_parametrix_time_le μ hB hC hK hE ht htT n x y)
    exact (summable_geometric_of_lt_one (by positivity) hsmall).mul_left _
  unfold measureHeatConvolution measureHeatParametrixTerm
  calc
    _ = ∫ s in Ioo 0 t, ∑' n : ℕ, spatialKernelCompose μ (K (t - s))
        (measureHeatLeftSignedResidual μ E n s) x y := by
      apply integral_congr_ae
      exact ae_restrict_of_forall_mem measurableSet_Ioo
        (fun s hs => parametrix_spatial_residual_tsum μ hB hC hK hE ht htT hs hsmall x y)
    _ = _ := (integral_tsum_of_summable_integral_norm hi hs).symm

theorem measureHeatCorrectedKernel_eq_sub_convolution
    {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    measureHeatCorrectedKernel μ K E t x y = K t x y -
      measureHeatConvolution μ K (measureHeatResidualSum μ E) t x y := by
  rw [measureHeatConvolution_parametrixResidualSum μ hB hC hK hE ht htT hsmall x y]
  rfl

end ArithCoh.Archimedean
