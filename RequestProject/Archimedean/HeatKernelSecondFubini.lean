module

public import RequestProject.Archimedean.HeatKernelSecondTimeProduct

/-! New reconstruction, 2026-10-10; requires fresh Lean validation.
Literal expansion of K*(E*E), with every change of integration order
justified by the previously derived absolute product estimates. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K E : ℝ → X → X → ℂ} {B C T t s : ℝ}

private theorem integrable_second_spatial_time_slice
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (fun u => C / Real.sqrt u) T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (x y : X) :
    Integrable (fun v : ℝ × X => K (t-s) x v.2 *
      spatialKernelCompose μ (E (s-v.1)) (E v.1) v.2 y)
      ((volume.restrict (Ioo 0 s)).prod μ) := by
  have hm : Measurable (fun v : ℝ × X => K (t-s) x v.2 *
      spatialKernelCompose μ (E (s-v.1)) (E v.1) v.2 y) := by
    exact (hK.measurable.comp (show Measurable (fun v : ℝ × X =>
      (t-s, x, v.2)) from by fun_prop)).mul
      ((measurable_measureHeatSpatialTimeIntegrand μ hE hE s).comp
        (show Measurable (fun v : ℝ × X => (v.1,v.2,y)) from by fun_prop))
  have hbound := ((integrable_secondHalfPower_pair C hs.1).const_mul (2/s)).mul_prod
    (hK.row_integrable (t-s) (sub_pos.mpr hs.2)
      ((sub_le_self t hs.1.le).trans htT) x).norm
  apply hbound.mono' hm.aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioo 0 s)) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Ioo)] with v hv
  rw [norm_mul]
  calc
    _ ≤ ‖K (t-s) x v.2‖ *
        ((2/s) * ((C / Real.sqrt (s-v.1)) * (C / Real.sqrt v.1))) :=
      mul_le_mul_of_nonneg_left
        (norm_measureHeatSpatialTimeIntegrand_le μ hE hE hs.1
          (hs.2.le.trans htT) hv v.2 y) (norm_nonneg _)
    _ = _ := by ring

/-- Expansion in the requested time order s,r and space order z,w. -/
theorem measureHeatConvolution_second_eq_nested
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (fun u => C / Real.sqrt u) T)
    (htT : t ≤ T) (x y : X) :
    measureHeatConvolution μ K (measureHeatConvolution μ E E) t x y =
      ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, ∫ z, ∫ w,
        K (t-s) x z * (E (s-r) z w * E r w y) ∂μ ∂μ := by
  unfold measureHeatConvolution
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change (∫ z, K (t-s) x z *
    (∫ r in Ioo 0 s, spatialKernelCompose μ (E (s-r)) (E r) z y) ∂μ) = _
  calc
    _ = ∫ z, (∫ r in Ioo 0 s,
        K (t-s) x z * spatialKernelCompose μ (E (s-r)) (E r) z y) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => (integral_const_mul _ _).symm
    _ = ∫ r in Ioo 0 s, ∫ z,
        K (t-s) x z * spatialKernelCompose μ (E (s-r)) (E r) z y ∂μ :=
      (integral_integral_swap (integrable_second_spatial_time_slice μ hK hE htT hs x y)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          unfold spatialKernelCompose
          exact (integral_const_mul _ _).symm

/-- The same literal nested integral is the genuine four-variable product
integral, with the time triangle explicitly masked in the square. -/
theorem integral_measureHeatSecondProduct_eq_nested
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (fun u => C / Real.sqrt u) T)
    (hC : 0 ≤ C) (ht : 0 < t) (htT : t ≤ T) (x y : X) :
    (∫ v, measureHeatSecondProduct K E t x y v
      ∂(((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod (μ.prod μ))) =
      ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, ∫ z, ∫ w,
        K (t-s) x z * (E (s-r) z w * E r w y) ∂μ ∂μ := by
  have hi := integrable_measureHeatSecondProduct μ hK hE hC ht htT x y
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  calc
    _ = ∫ r in Ioo 0 t, if r < s then
        (∫ z, ∫ w, K (t-s) x z * (E (s-r) z w * E r w y) ∂μ ∂μ) else 0 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      by_cases hrs : r < s
      · simp only [measureHeatSecondProduct, if_pos hrs]
        exact integral_prod _ (integrable_measureHeatSecondSpatialProduct μ hK hE
          htT hs ⟨hr.1, hrs⟩ x y)
      · simp only [measureHeatSecondProduct, if_neg hrs, integral_zero]
    _ = _ := heatTimeTriangle_row_eq
      (fun s r => ∫ z, ∫ w,
        K (t-s) x z * (E (s-r) z w * E r w y) ∂μ ∂μ) t s hs

/-- Genuine right-associated second correction equals its absolutely
integrable full time/space density. No reassociation identity is assumed. -/
theorem measureHeatConvolution_second_eq_product
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (fun u => C / Real.sqrt u) T)
    (hC : 0 ≤ C) (ht : 0 < t) (htT : t ≤ T) (x y : X) :
    measureHeatConvolution μ K (measureHeatConvolution μ E E) t x y =
      ∫ v, measureHeatSecondProduct K E t x y v
        ∂(((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod (μ.prod μ)) := by
  rw [measureHeatConvolution_second_eq_nested μ hK hE htT x y,
    integral_measureHeatSecondProduct_eq_nested μ hK hE hC ht htT x y]

end ArithCoh.Archimedean
