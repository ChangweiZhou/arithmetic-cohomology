module

public import RequestProject.Jorgenson.Degeneration.ConformalGlobalArea
public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

/-! # Native global area on the actual plumbing fibres -/

@[expose] public noncomputable section
open Set Topology MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]

local instance (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) :=
  borel (Fiber B τ)
local instance (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
local instance (B : BaseCharts X) (τ : Parameter) : SecondCountableTopology (Fiber B τ) :=
  fiberSecondCountable B τ
local instance (B : BaseCharts X) (τ : Parameter) : Nonempty (Fiber B τ) :=
  ⟨neckInclusion B τ τ.neck_nonempty.some⟩

/-- Native area of the SAME constructed global metric on the actual compact plumbing fibre. -/
def graftedArea (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : Measure (Fiber B τ) :=
  (graftedMetric B τ hfirst hsecond A).area

/-- The actual global fibre area has the original local chart restriction law. -/
theorem graftedArea_apply (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X)))
    (i : BaseMetricIndex X ⊕ Unit) (s : Set (Fiber B τ)) (hs : MeasurableSet s)
    (hsub : s ⊆ (metricChart B τ i).source) :
    graftedArea B τ hfirst hsecond A s =
      (graftedMetric B τ hfirst hsecond A).chartArea i s :=
  (graftedMetric B τ hfirst hsecond A).area_apply i s hs hsub

/-- On the original neck chart, native global fibre area integrates the SAME actual neckDensity. -/
theorem graftedArea_neck_integral (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X)))
    (s : Set (Fiber B τ)) (hs : MeasurableSet s)
    (hsub : s ⊆ (metricChart B τ (Sum.inr ())).source) :
    graftedArea B τ hfirst hsecond A s =
      ∫⁻ z in chartRegion (c := metricChart B τ) (Sum.inr ()) s,
        ENNReal.ofReal (neckDensity τ (A.weight ⟨B.first,hfirst⟩)
          (A.weight ⟨B.second,hsecond⟩) z) := by
  rw [graftedArea_apply B τ hfirst hsecond A _ s hs hsub,
    AtlasMetric.chartArea_region _ _ s hs,
    AtlasMetric.coordinateArea_apply _ _ _ (chartRegion_measurable _ s hs)
      (fun z hz => hz.1)]
  rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
