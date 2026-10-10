module

public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds

/-! Absolute spatial and time summability justify convolution of the literal
Volterra series. This is a fresh reconstruction, with no interchange premise. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem summable_heatResidualProfile {C t : ℝ} (hC : 0 ≤ C)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) :
    Summable (fun n : ℕ => heatResidualProfile C n t) := by
  exact (summable_geometric_of_lt_one (by positivity) hsmall).mul_left _

theorem summable_integral_norm_residual_spatial
    {E : ℝ → X → X → ℂ} {C T t s : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hs : s ∈ Ioo 0 t)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    Summable (fun n : ℕ => ∫ z,
      ‖E (t - s) x z * measureHeatLeftSignedResidual μ E n s z y‖ ∂μ) := by
  have hsmall_s : 2 * Real.pi * C * Real.sqrt s < 1 := by
    calc
      _ ≤ 2 * Real.pi * C * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2.le) (by positivity)
      _ < 1 := hsmall
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun z => norm_nonneg _))
    (fun n => integral_norm_measureHeatSpatialTimeProduct_le μ hE
      (envelope_measureHeatLeftSignedResidual μ hC hE n) ht htT hs x y)
  simpa only [mul_assoc] using
    (summable_heatResidualProfile hC hsmall_s).mul_left
      ((2 / t) * heatResidualProfile C 0 (t - s))

theorem residual_spatial_tsum
    {E : ℝ → X → X → ℂ} {C T t s : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (hs : s ∈ Ioo 0 t)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    spatialKernelCompose μ (E (t - s)) (measureHeatResidualSum μ E s) x y =
      ∑' n : ℕ, spatialKernelCompose μ (E (t - s))
        (measureHeatLeftSignedResidual μ E n s) x y := by
  have hi (n : ℕ) := integrable_measureHeatConvolution_spatial μ hE
    (envelope_measureHeatLeftSignedResidual μ hC hE n) htT hs x y
  have hh := integral_tsum_of_summable_integral_norm hi
    (summable_integral_norm_residual_spatial μ hC hE ht htT hs hsmall x y)
  simpa only [spatialKernelCompose, measureHeatResidualSum, tsum_mul_left] using hh.symm

theorem integral_norm_residual_time_le
    {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T) (n : ℕ) (x y : X) :
    (∫ s in Ioo 0 t, ‖spatialKernelCompose μ (E (t - s))
      (measureHeatLeftSignedResidual μ E n s) x y‖) ≤
        heatResidualProfile C (n + 1) t / t := by
  have hn := envelope_measureHeatLeftSignedResidual μ hC hE n
  have hp := integrableOn_heatResidualProfile_product hC ht n
  have hi := integrableOn_measureHeatConvolution_time μ hE hn ht htT hp x y
  calc
    _ ≤ ∫ s in Ioo 0 t, (2 / t) *
        (heatResidualProfile C 0 (t - s) * heatResidualProfile C n s) := by
      apply integral_mono_ae hi.norm (hp.const_mul _)
      exact ae_restrict_of_forall_mem measurableSet_Ioo
        (fun s hs => norm_measureHeatSpatialTimeIntegrand_le μ hE hn ht htT hs x y)
    _ = (2 / t) * ∫ s in Ioo 0 t,
        heatResidualProfile C 0 (t - s) * heatResidualProfile C n s := integral_const_mul _ _
    _ ≤ (2 / t) * (heatResidualProfile C (n + 1) t / 2) :=
      mul_le_mul_of_nonneg_left (integral_heatResidualProfile_product_le hC ht n) (by positivity)
    _ = _ := by ring

theorem measureHeatConvolution_residualSum
    {E : ℝ → X → X → ℂ} {C T t : ℝ}
    (hC : 0 ≤ C) (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
    (ht : 0 < t) (htT : t ≤ T)
    (hsmall : 2 * Real.pi * C * Real.sqrt t < 1) (x y : X) :
    measureHeatConvolution μ E (measureHeatResidualSum μ E) t x y =
      ∑' n : ℕ, measureHeatConvolution μ E
        (measureHeatLeftSignedResidual μ E n) t x y := by
  have hi (n : ℕ) := integrableOn_measureHeatConvolution_time μ hE
    (envelope_measureHeatLeftSignedResidual μ hC hE n) ht htT
    (integrableOn_heatResidualProfile_product hC ht n) x y
  have hs : Summable (fun n : ℕ => ∫ s in Ioo 0 t,
      ‖spatialKernelCompose μ (E (t - s))
        (measureHeatLeftSignedResidual μ E n s) x y‖) := by
    apply Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun s => norm_nonneg _))
      (fun n => integral_norm_residual_time_le μ hC hE ht htT n x y)
    exact ((summable_heatResidualProfile hC hsmall).comp_injective
      (fun _ _ h => Nat.add_right_cancel h)).div_const t
  unfold measureHeatConvolution
  calc
    _ = ∫ s in Ioo 0 t, ∑' n : ℕ, spatialKernelCompose μ (E (t - s))
        (measureHeatLeftSignedResidual μ E n s) x y := by
      apply integral_congr_ae
      exact ae_restrict_of_forall_mem measurableSet_Ioo
        (fun s hs => residual_spatial_tsum μ hC hE ht htT hs hsmall x y)
    _ = _ := (integral_tsum_of_summable_integral_norm hi hs).symm

end ArithCoh.Archimedean
