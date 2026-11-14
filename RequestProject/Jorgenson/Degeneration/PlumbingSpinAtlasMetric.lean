module
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphicSpin
public import RequestProject.Jorgenson.Degeneration.ConformalMetricRechart
public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric

/-! The SAME original grafted metric read in the actual finite holomorphic
spin atlas. All mixed transitions are produced from original maximal-atlas
membership, and the read-weight comparison is proved for every original chart. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
include hcharts hfirst hsecond

theorem plumbing_metric_spin_mixed_holomorphic (i j : (BaseMetricIndex X ⊕ Unit) ⊕ (S.ι ⊕ Unit)) :
    transition (Sum.elim (metricChart B τ) (differentialChart B τ S)) i j ∈ complexGroupoid := by
  letI := fiberChartedSpace B τ
  letI := fiber_isManifold B τ hfirst hsecond
  have hn : (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
      (neck_openEmbedding B τ) ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    apply complexGroupoid.subset_maximalAtlas
    exact Set.mem_range_self (Sum.inr ())
  have hm (i : BaseMetricIndex X ⊕ Unit) :
      metricChart B τ i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    cases i with
    | inl i =>
      exact OpenGluing.lifted_subtype_mem_maximalAtlas complexGroupoid (metricExterior_subset B)
        B.metricExterior_nonempty B.exterior_nonempty (exterior_openEmbedding B τ) i.val
        (lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond i.val i.property)
    | inr i => exact hn
  have hs (i : S.ι ⊕ Unit) :
      differentialChart B τ S i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    cases i with
    | inl i => exact lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond (S.chart i) (hcharts i)
    | inr i => exact hn
  have hall (i : (BaseMetricIndex X ⊕ Unit) ⊕ (S.ι ⊕ Unit)) :
      Sum.elim (metricChart B τ) (differentialChart B τ S) i ∈
        complexGroupoid.maximalAtlas (Fiber B τ) := by
    cases i with
    | inl i => exact hm i
    | inr i => exact hs i
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hall i) (hall j)

def plumbingSpinAtlasMetric (A : AtlasMetric (baseMetricChart (X := X))) :
    AtlasMetric (differentialChart B τ S) :=
  (graftedMetric B τ hfirst hsecond A).rechart (differentialChart B τ S)
    (plumbing_metric_spin_mixed_holomorphic B τ S hcharts hfirst hsecond)
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).cover

theorem plumbingSpinAtlasMetric_original_weight (A : AtlasMetric (baseMetricChart (X := X)))
    (i : S.ι ⊕ Unit) (z : ℂ) (hz : z ∈ (differentialChart B τ S i).target)
    (j : BaseMetricIndex X ⊕ Unit)
    (hj : (differentialChart B τ S i).symm z ∈ (metricChart B τ j).source) :
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight i z =
      Complex.normSq (deriv (transition
        (Sum.elim (metricChart B τ) (differentialChart B τ S)) (.inr i) (.inl j)) z) *
        (graftedMetric B τ hfirst hsecond A).weight j
          (metricChart B τ j ((differentialChart B τ S i).symm z)) :=
  (graftedMetric B τ hfirst hsecond A).readWeight_eq (differentialChart B τ S)
    (plumbing_metric_spin_mixed_holomorphic B τ S hcharts hfirst hsecond) i hz j hj

theorem plumbingSpinAtlasMetric_neck_weight (A : AtlasMetric (baseMetricChart (X := X)))
    {z : ℂ} (hz : z ∈ τ.neck) :
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight (.inr ()) z =
      neckDensity τ (A.weight ⟨B.first,hfirst⟩) (A.weight ⟨B.second,hsecond⟩) z := by
  let e := differentialChart B τ S (.inr ())
  have ht : z ∈ e.target := by
    simpa only [e,differentialChart,liftedChart,OpenPartialHomeomorph.lift_openEmbedding_target,
      neckDifferentialAtlas,Opens.openPartialHomeomorphSubtypeCoe_target] using hz
  have hp : e.symm z ∈ (metricChart B τ (.inr ())).source := e.map_target ht
  have hh := plumbingSpinAtlasMetric_original_weight B τ S hcharts hfirst hsecond A
    (.inr ()) z ht (.inr ()) hp
  have hd : deriv (transition (Sum.elim (metricChart B τ) (differentialChart B τ S))
      (.inr (.inr ())) (.inl (.inr ()))) z = 1 :=
    transition_deriv_self (fun _ : Unit => e) () ht
  have hv : metricChart B τ (.inr ()) (e.symm z) = z := e.right_inv ht
  rw [hd,Complex.normSq_one,one_mul,hv] at hh
  exact hh

end ArithCoh.Jorgenson.Degeneration.Plumbing
