module
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2IntegralTests
public import RequestProject.Archimedean.HeatKernelSchurConvolutionAbsolute

/-! # Absolute time-space Fubini with original compact radial tests

The existing mass-profile proofs supply the spatial bounds. Compactness is
required only of the testing function, not of the infinite-cylinder kernel.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialHeatConvolution_test_time_product
    {K L : ℝ → ℝ → ℝ → ℂ} {p q : ℝ → ℝ} {T t M : ℝ}
    (hK : MeasureHeatKernelEnvelope (volume : Measure ℝ) K p T)
    (hL : MeasureHeatKernelEnvelope (volume : Measure ℝ) L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))
    (u : RadialL2) (hM : 0 ≤ M) (hu : ∀ᵐ y ∂volume, ‖u y‖ ≤ M) (v : RadialTest) :
    Integrable (fun w : ℝ × ℝ => inner ℂ (v w.2)
      (∫ y, spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y * u y))
      ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ)) := by
  have hV : Integrable (fun x : ℝ => ‖v x‖) :=
    (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).norm
  have hmK := measurable_measureHeatSpatialTimeIntegrand (volume : Measure ℝ) hK hL t
  have hmprod : Measurable (fun w : (ℝ × ℝ) × ℝ =>
      spatialKernelCompose volume (K (t - w.1.1)) (L w.1.1) w.1.2 w.2 * u w.2) :=
    (hmK.comp (show Measurable (fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.1.2, w.2)) from by fun_prop)).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  have hm : AEStronglyMeasurable (fun w : ℝ × ℝ => inner ℂ (v w.2)
      (∫ y, spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y * u y))
      ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ)) :=
    (v.contDiff.continuous.measurable.comp measurable_snd).aestronglyMeasurable.inner
      (hmprod.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  apply ((hpq.const_mul M).mul_prod hV).mono' hm
  have hsAE : ∀ᵐ w : ℝ × ℝ ∂((volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ)),
      w.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hsAE] with w hw
  calc
    _ ≤ ‖v w.2‖ * ‖∫ y, spatialKernelCompose volume (K (t - w.1)) (L w.1) w.2 y * u y‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖v w.2‖ * (M * (p (t - w.1) * q w.1)) := mul_le_mul_of_nonneg_left
      (norm_heatSpatialTime_action_le volume hK hL htT hw hM u hu w.2) (norm_nonneg _)
    _ = _ := by ring

end ArithCoh.Jorgenson.Degeneration.Spin
