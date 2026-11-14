module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspGlobalMetric
public import RequestProject.Jorgenson.Degeneration.ConformalGlobalArea

/-! # Native global area of the actual cusp-limit metric -/
@[expose] public noncomputable section
open Set Topology MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
local instance : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
local instance (B : BaseCharts X) : MeasurableSpace B.puncturedNormalization :=
  borel B.puncturedNormalization
local instance (B : BaseCharts X) : BorelSpace B.puncturedNormalization := ⟨rfl⟩
local instance (B : BaseCharts X) : Nonempty B.puncturedNormalization :=
  puncturedNormalization_nonempty B

def cuspGlobalArea (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : Measure B.puncturedNormalization :=
  (cuspGlobalMetric B hfirst hsecond A).area

theorem cuspGlobalArea_chart_integral (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X ⊕ Bool)
    (s : Set B.puncturedNormalization) (hs : MeasurableSet s)
    (hsub : s ⊆ (cuspMetricChart B i).source) :
    cuspGlobalArea B hfirst hsecond A s =
      ∫⁻ z in chartRegion (c := cuspMetricChart B) i s,
        ENNReal.ofReal (cuspMetricWeight B hfirst hsecond A i z) := by
  rw [cuspGlobalArea, AtlasMetric.area_apply _ i s hs hsub,
    AtlasMetric.chartArea_region _ i s hs,
    AtlasMetric.coordinateArea_apply _ i _ (chartRegion_measurable i s hs)
      (fun z hz => hz.1)]
  rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
