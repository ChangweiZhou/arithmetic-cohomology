module
public import RequestProject.Jorgenson.Degeneration.ConformalGlobalArea
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Genuine native area integrals in every original conformal chart.
The formulas follow from the constructed area measure and its density,
including the complete Bochner integral; no integration identity is supplied. -/
@[expose] public noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Conformal
variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M]
variable {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)

theorem AtlasMetric.area_restrict_chart (i : ι) :
    A.area.restrict (c i).source = A.chartArea i := by
  ext s hs
  rw [Measure.restrict_apply hs,
    A.area_apply i _ (hs.inter (c i).open_source.measurableSet) inter_subset_right]
  exact measure_inter_conull (A.chartArea_source_compl i)

theorem AtlasMetric.area_lintegral_chart (i : ι) (f : M → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in (c i).source, f p ∂A.area =
      ∫⁻ z in (c i).target, ENNReal.ofReal (A.weight i z) * f ((c i).symm z) := by
  rw [A.area_restrict_chart i]
  change (∫⁻ p, f p ∂(A.coordinateArea i).map (c i).symm) = _
  rw [lintegral_map' hf.aemeasurable (A.inverseChart_aemeasurable i)]
  exact lintegral_withDensity_eq_lintegral_mul₀'
    ((A.smooth i).continuousOn.aemeasurable (c i).open_target.measurableSet).ennreal_ofReal
    (hf.aemeasurable.comp_aemeasurable (A.inverseChart_aemeasurable i))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem AtlasMetric.area_integral_chart (i : ι) (f : M → F) (hf : StronglyMeasurable f) :
    ∫ p in (c i).source, f p ∂A.area =
      ∫ z in (c i).target, A.weight i z • f ((c i).symm z) := by
  rw [A.area_restrict_chart i]
  change (∫ p, f p ∂(A.coordinateArea i).map (c i).symm) = _
  rw [integral_map (A.inverseChart_aemeasurable i) hf.aestronglyMeasurable]
  rw [AtlasMetric.coordinateArea,integral_withDensity_eq_integral_toReal_smul₀
    ((A.smooth i).continuousOn.aemeasurable (c i).open_target.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (A.positive i z hz).le]

theorem AtlasMetric.area_integral_supported (i : ι) (f : M → F) (hf : StronglyMeasurable f)
    (hsupport : Function.support f ⊆ (c i).source) :
    ∫ p, f p ∂A.area =
      ∫ z in (c i).target, A.weight i z • f ((c i).symm z) := by
  rw [← A.area_integral_chart i f hf]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => Function.notMem_support.mp (fun h => hp (hsupport h)))).symm

end ArithCoh.Jorgenson.Degeneration.Conformal
