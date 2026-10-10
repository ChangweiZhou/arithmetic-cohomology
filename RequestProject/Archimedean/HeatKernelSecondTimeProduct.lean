module

public import RequestProject.Archimedean.HeatKernelSecondSpatialProduct
public import RequestProject.Archimedean.ChartHeatTimeBeta
public import RequestProject.Archimedean.HeatTimeTriangle

/-! New reconstruction, 2026-10-10; requires fresh Lean validation.
The full literal second-correction density is absolutely integrable on
(time square) × (space square), masked by r < s. The half-power time
triangle bound is derived from the exact beta integral. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem integrable_secondHalfPower_pair (C : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r => (C / Real.sqrt (s-r)) * (C / Real.sqrt r)) (Ioo 0 s) := by
  change Integrable (fun r => (C / Real.sqrt (s-r)) * (C / Real.sqrt r))
    (volume.restrict (Ioo 0 s))
  have hi : Integrable (fun r => C^2 *
      ((Real.sqrt (s-r))⁻¹ * (Real.sqrt r)⁻¹)) (volume.restrict (Ioo 0 s)) :=
    (integrableOn_chartHeatTime_inv_sqrt_pair hs).const_mul (C^2)
  apply hi.congr
  exact Filter.Eventually.of_forall fun r => by dsimp only; ring

theorem integral_secondHalfPower_pair (C : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ r in Ioo 0 s, (C / Real.sqrt (s-r)) * (C / Real.sqrt r)) = C^2 * Real.pi := by
  calc
    _ = ∫ r in Ioo 0 s, C^2 * ((Real.sqrt (s-r))⁻¹ * (Real.sqrt r)⁻¹) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by ring
    _ = _ := by rw [integral_const_mul, integral_chartHeatTime_inv_sqrt_pair hs]

private theorem heatTimeTriangle_integrable_row
    {Z : Type*} [NormedAddCommGroup Z]
    (F : ℝ → Z) {s t : ℝ} (hs : s ∈ Ioo 0 t)
    (hF : IntegrableOn F (Ioo 0 s)) :
    IntegrableOn (fun r => if r < s then F r else 0) (Ioo 0 t) := by
  classical
  change Integrable ((Iio s).indicator F) (volume.restrict (Ioo 0 t))
  rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio]
  have he : Iio s ∩ Ioo 0 t = Ioo 0 s := by
    ext r
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans hs.2⟩
  rwa [he]

theorem integrable_secondHalfPower_time_triangle (C t : ℝ) (hC : 0 ≤ C) :
    Integrable (fun v : ℝ × ℝ => if v.2 < v.1 then
      (C / Real.sqrt (v.1-v.2)) * (C / Real.sqrt v.2) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
  classical
  have hm : Measurable (fun v : ℝ × ℝ => if v.2 < v.1 then
      (C / Real.sqrt (v.1-v.2)) * (C / Real.sqrt v.2) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      heatTimeTriangle_integrable_row _ hs (integrable_secondHalfPower_pair C hs.1)
  · apply (integrable_const (C^2 * Real.pi)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    symm
    calc
      _ = ∫ r in Ioo 0 t, if r < s then
          (C / Real.sqrt (s-r)) * (C / Real.sqrt r) else 0 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun r => by
          dsimp only
          split_ifs
          · exact Real.norm_of_nonneg (mul_nonneg
              (div_nonneg hC (Real.sqrt_nonneg _)) (div_nonneg hC (Real.sqrt_nonneg _)))
          · exact norm_zero
      _ = ∫ r in Ioo 0 s, (C / Real.sqrt (s-r)) * (C / Real.sqrt r) :=
        heatTimeTriangle_row_eq
          (fun s r => (C / Real.sqrt (s-r)) * (C / Real.sqrt r)) t s hs
      _ = _ := integral_secondHalfPower_pair C hs.1

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K E : ℝ → X → X → ℂ} {B C T t : ℝ}

def measureHeatSecondProduct (K E : ℝ → X → X → ℂ) (t : ℝ) (x y : X)
    (v : (ℝ × ℝ) × (X × X)) : ℂ :=
  if v.1.2 < v.1.1 then
    K (t-v.1.1) x v.2.1 * (E (v.1.1-v.1.2) v.2.1 v.2.2 * E v.1.2 v.2.2 y)
  else 0

theorem measurable_measureHeatSecondProduct
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (fun u => C / Real.sqrt u) T)
    (t : ℝ) (x y : X) : Measurable (measureHeatSecondProduct K E t x y) := by
  classical
  unfold measureHeatSecondProduct
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) _ measurable_const
  exact (hK.measurable.comp (show Measurable (fun v : (ℝ × ℝ) × (X × X) =>
    (t-v.1.1, x, v.2.1)) from by fun_prop)).mul
    ((hE.measurable.comp (show Measurable (fun v : (ℝ × ℝ) × (X × X) =>
      (v.1.1-v.1.2, v.2.1, v.2.2)) from by fun_prop)).mul
      (hE.measurable.comp (show Measurable (fun v : (ℝ × ℝ) × (X × X) =>
        (v.1.2, v.2.2, y)) from by fun_prop)))

/-- Absolute integrability on the full time/space product, before any
spatial cancellation. The time square is masked by r < s. -/
theorem integrable_measureHeatSecondProduct
    (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
    (hE : MeasureHeatKernelEnvelope μ E (fun u => C / Real.sqrt u) T)
    (hC : 0 ≤ C) (ht : 0 < t) (htT : t ≤ T) (x y : X) :
    Integrable (measureHeatSecondProduct K E t x y)
      (((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod (μ.prod μ)) := by
  classical
  refine integrable_prod_of_integral_norm_le _ (μ.prod μ) _
    (fun v : ℝ × ℝ => (4*B/t) * (if v.2 < v.1 then
      (C / Real.sqrt (v.1-v.2)) * (C / Real.sqrt v.2) else 0))
    (measurable_measureHeatSecondProduct μ hK hE t x y).stronglyMeasurable ?_
    ((integrable_secondHalfPower_time_triangle C t hC).const_mul _) ?_
  · rw [Measure.prod_restrict]
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    intro v hv
    rcases hv with ⟨hs, hr⟩
    by_cases hrs : v.2 < v.1
    · simpa only [measureHeatSecondProduct, if_pos hrs] using
        integrable_measureHeatSecondSpatialProduct μ hK hE htT hs ⟨hr.1, hrs⟩ x y
    · simp only [measureHeatSecondProduct, if_neg hrs]
      exact integrable_zero _ _ _
  · rw [Measure.prod_restrict]
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    intro v hv
    rcases hv with ⟨hs, hr⟩
    by_cases hrs : v.2 < v.1
    · simpa only [measureHeatSecondProduct, if_pos hrs] using
        integral_norm_measureHeatSecondSpatialProduct_le μ hK hE ht htT hs ⟨hr.1, hrs⟩ x y
    · simp only [measureHeatSecondProduct, if_neg hrs, norm_zero, integral_zero, mul_zero, le_refl]

end ArithCoh.Archimedean
