module

public import RequestProject.Jorgenson.Degeneration.ConformalAreaCoordinateChange
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Native local surface area measures of the original metric atlas -/

@[expose] public noncomputable section
open Set Topology MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Conformal

variable {M ι : Type*} [TopologicalSpace M] {c : ι → OpenPartialHomeomorph M ℂ}

/-- Native coordinate area, with the actual chart target restriction. -/
def AtlasMetric.coordinateArea (A : AtlasMetric c) (i : ι) : Measure ℂ :=
  (volume.restrict (c i).target).withDensity (fun z => ENNReal.ofReal (A.weight i z))

theorem AtlasMetric.coordinateArea_apply (A : AtlasMetric c) (i : ι)
    (s : Set ℂ) (hs : MeasurableSet s) (hsub : s ⊆ (c i).target) :
    A.coordinateArea i s = ∫⁻ z in s, ENNReal.ofReal (A.weight i z) := by
  rw [AtlasMetric.coordinateArea, withDensity_apply _ hs,
    Measure.restrict_restrict hs, inter_eq_left.mpr hsub]

/-- The original coordinate area measures agree on every actual holomorphic overlap. -/
theorem AtlasMetric.coordinateArea_overlap (A : AtlasMetric c) (i j : ι)
    (s : Set ℂ) (hs : MeasurableSet s) (hsub : s ⊆ (transition c i j).source) :
    A.coordinateArea j ((transition c i j) '' s) = A.coordinateArea i s := by
  have hd : ∀ z ∈ s, HasFDerivWithinAt (transition c i j)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (transition c i j) z)).restrictScalars ℝ) s z := by
    intro z hz
    exact ((transition_hasDerivAt c A.holomorphic i j (hsub hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hi := (transition c i j).injOn.mono hsub
  have hm := measurable_image_of_fderivWithin hs hd hi
  rw [A.coordinateArea_apply j _ hm (by
    rintro _ ⟨z, hz, rfl⟩
    exact (transition c i j).map_source (hsub hz) |>.1),
    A.coordinateArea_apply i s hs (fun z hz => (hsub hz).1)]
  exact A.area_coordinate_change i j s hs hsub

variable [MeasurableSpace M] [BorelSpace M]

/-- The actual inverse chart is measurable for its native metric area measure. -/
theorem AtlasMetric.inverseChart_aemeasurable (A : AtlasMetric c) (i : ι) :
    AEMeasurable (c i).symm (A.coordinateArea i) := by
  exact ((c i).symm.continuousOn.aemeasurable (c i).open_target.measurableSet).mono'
    (withDensity_absolutelyContinuous _ _)

/-- Local area on the actual surface, pushed forward through its original inverse chart. -/
def AtlasMetric.chartArea (A : AtlasMetric c) (i : ι) : Measure M :=
  (A.coordinateArea i).map (c i).symm

theorem AtlasMetric.chartArea_apply (A : AtlasMetric c) (i : ι)
    (s : Set M) (hs : MeasurableSet s) :
    A.chartArea i s = A.coordinateArea i ((c i).symm ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable (A.inverseChart_aemeasurable i) hs

omit [MeasurableSpace M] [BorelSpace M] in
/-- The native coordinate measure is concentrated on the actual chart target. -/
theorem AtlasMetric.coordinateArea_target_compl (A : AtlasMetric c) (i : ι) :
    A.coordinateArea i ((c i).target)ᶜ = 0 := by
  rw [AtlasMetric.coordinateArea, withDensity_apply _ (c i).open_target.measurableSet.compl,
    Measure.restrict_restrict (c i).open_target.measurableSet.compl]
  simp

/-- The surface measure has no mass outside the actual original chart domain. -/
theorem AtlasMetric.chartArea_source_compl (A : AtlasMetric c) (i : ι) :
    A.chartArea i ((c i).source)ᶜ = 0 := by
  rw [A.chartArea_apply i _ (c i).open_source.measurableSet.compl]
  apply measure_mono_null _ (A.coordinateArea_target_compl i)
  intro z hz hzt
  exact hz ((c i).map_target hzt)

end ArithCoh.Jorgenson.Degeneration.Conformal
