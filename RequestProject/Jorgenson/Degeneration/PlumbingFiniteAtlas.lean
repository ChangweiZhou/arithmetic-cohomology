module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.AtlasMetricReindex
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic

/-! # A fixed finite atlas index for the actual metric plumbing family

Use the fixed base finite atlas on the smaller exterior and one neck chart.
The chart index does not depend on τ. The metric is the original grafted
metric read in these charts; it is not a second metric or a second surface.
This uses the common Surface.FiniteHolAtlas interface for subsequent analysis.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

def finiteMetricIndex (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) :
    S.ι ⊕ Unit → BaseMetricIndex X ⊕ Unit
  | .inl i => .inl ⟨S.chart i, hcharts i⟩
  | .inr u => .inr u

def finitePlumbingChart (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) (i : S.ι ⊕ Unit) :
    OpenPartialHomeomorph (Fiber B τ) ℂ := metricChart B τ (finiteMetricIndex S hcharts i)

theorem finitePlumbing_cover (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) (p : Fiber B τ) :
    ∃ i, p ∈ (finitePlumbingChart B τ S hcharts i).source := by
  rcases metric_cover B τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · obtain ⟨i, hi⟩ := S.cover (x : X)
    refine ⟨Sum.inl i, ?_⟩
    change metricExteriorInclusion B τ x ∈
      ((restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty
        ⟨S.chart i, hcharts i⟩).lift_openEmbedding (metricExterior_openEmbedding B τ)).source
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨x, ?_, rfl⟩
    rw [restrictionChart, OpenPartialHomeomorph.subtypeRestr_source]
    exact hi
  · refine ⟨Sum.inr (), ?_⟩
    change neckInclusion B τ z ∈
      ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
        (neck_openEmbedding B τ)).source
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨z, mem_univ _, rfl⟩

/-- The common finite-atlas interface on the actual plumbing surface, with
one fixed index type `S.ι ⊕ Unit` for all smoothing parameters. -/
def finitePlumbingAtlas (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) : FiniteHolAtlas (Fiber B τ) where
  ι := S.ι ⊕ Unit
  fintype := by letI := S.fintype; infer_instance
  chart := finitePlumbingChart B τ S hcharts
  cover := finitePlumbing_cover B τ S hcharts
  holo i j := metricChart_holomorphic B τ hfirst hsecond
    (finiteMetricIndex S hcharts i) (finiteMetricIndex S hcharts j)

/-- The original global metric on this finite atlas. -/
def finitePlumbingMetric (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    AtlasMetric (finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart :=
  (graftedMetric B τ hfirst hsecond A).reindex (finiteMetricIndex S hcharts)
    (finitePlumbing_cover B τ S hcharts)

theorem finitePlumbingMetric_neck_weight (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (z : ℂ) :
    (finitePlumbingMetric B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) z =
      neckDensity τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) z := rfl

theorem finitePlumbingMetric_exterior_weight (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : S.ι) (z : ℂ) :
    (finitePlumbingMetric B τ S hcharts hfirst hsecond A).weight (Sum.inl i) z =
      A.weight ⟨S.chart i, hcharts i⟩ z := rfl

theorem finitePlumbingChart_core (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) (t : ℝ) :
    finitePlumbingChart B τ S hcharts (Sum.inr ()) (coreCurve B τ t) = corePoint τ t := by
  change coreCoordinate B τ t = corePoint τ t
  rw [coreCoordinate_eq]

theorem finitePlumbingMetric_core_geodesic (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    (finitePlumbingMetric B τ S hcharts hfirst hsecond A).GeodesicInChart (Sum.inr ()) (coreCurve B τ) :=
  coreCurve_geodesic B τ hfirst hsecond A

end ArithCoh.Jorgenson.Degeneration.Plumbing
