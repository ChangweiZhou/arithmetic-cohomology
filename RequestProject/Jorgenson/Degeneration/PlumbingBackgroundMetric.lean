module

public import RequestProject.Jorgenson.Degeneration.ConformalMetricRestriction
public import RequestProject.Jorgenson.Degeneration.ConformalMetricGluing
public import RequestProject.Jorgenson.Degeneration.GluingAtlasRestriction
public import RequestProject.Jorgenson.Degeneration.PlumbingGraftCover
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric

/-! # Fixed background metrics and the holomorphic graft cover

The only metric input is a fixed smooth conformal metric on the base curve.
Its restriction to the smaller exterior and the explicit positive neck
metric are constructed here. Their global gluing still requires the
forward overlap tensor identity, to be proved from the exact end matches.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

omit [ChartedSpace ℂ X] [IsManifold complexModel ∞ X] in
theorem first_outer_mem_metricExterior (B : BaseCharts X) {x : X}
    (hx : x ∈ B.first.source) (hr : (1 / 2 : ℝ) < ‖B.first x‖) : x ∈ B.metricExterior := by
  rintro (⟨z,hz,heq⟩ | ⟨z,hz,heq⟩)
  · have hn : ‖z‖ ≤ (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [← heq, B.first.right_inv (half_disk_subset B.first_disk hz)] at hr
    linarith
  · exact Set.disjoint_left.mp B.disjoint hx (heq ▸ B.second.map_target (half_disk_subset B.second_disk hz))

omit [ChartedSpace ℂ X] [IsManifold complexModel ∞ X] in
theorem BaseCharts.metricExterior_nonempty (B : BaseCharts X) : Nonempty B.metricExterior := by
  have hz : (3 / 4 : ℂ) ∈ B.first.target := by
    apply B.first_disk
    norm_num [Metric.mem_closedBall, dist_zero_right]
  refine ⟨⟨B.first.symm (3 / 4), first_outer_mem_metricExterior B (B.first.map_target hz) ?_⟩⟩
  rw [B.first.right_inv hz]
  norm_num

/-- All holomorphic charts on the fixed base, including the marked charts. -/
abbrev BaseMetricIndex (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  {c : OpenPartialHomeomorph X ℂ // c ∈ complexGroupoid.maximalAtlas X}

def baseMetricChart (i : BaseMetricIndex X) : OpenPartialHomeomorph X ℂ := i.val

/-- A fixed background metric restricted to the fixed exterior. -/
def exteriorAtlasMetric (B : BaseCharts X) (A : AtlasMetric (baseMetricChart (X := X))) :=
  A.restrict B.metricExterior B.metricExterior_nonempty

def neckAtlasMetric (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    AtlasMetric (fun _ : Unit => τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty) := by
  let A₁ := A.weight ⟨B.first, hfirst⟩
  let A₂ := A.weight ⟨B.second, hsecond⟩
  have h1 : ContDiffOn ℝ ∞ A₁ (Metric.ball 0 1) :=
    (A.smooth ⟨B.first,hfirst⟩).mono (Metric.ball_subset_closedBall.trans B.first_disk)
  have h2 : ContDiffOn ℝ ∞ A₂ (Metric.ball 0 1) :=
    (A.smooth ⟨B.second,hsecond⟩).mono (Metric.ball_subset_closedBall.trans B.second_disk)
  apply oneChartMetric (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty) rfl
    (neckDensity τ A₁ A₂) (by
      simpa only [Opens.openPartialHomeomorphSubtypeCoe_target] using neckDensity_smooth τ A₁ A₂ h1 h2)
  intro z hz
  rw [Opens.openPartialHomeomorphSubtypeCoe_target] at hz
  apply neckDensity_pos τ A₁ A₂ hz
  · exact A.positive ⟨B.first,hfirst⟩ z (B.first_disk (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.le))
  · exact A.positive ⟨B.second,hsecond⟩ (neckSwap τ z) (B.second_disk (by
      simpa [Metric.mem_closedBall, dist_zero_right] using (neckSwap_mem τ hz).2.le))

/-- The global atlas used by the metric graft on the unchanged fiber. -/
def metricChart (B : BaseCharts X) (τ : Parameter) :
    BaseMetricIndex X ⊕ Unit → OpenPartialHomeomorph (Fiber B τ) ℂ :=
  liftedChart (metricExterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty)
    (fun _ : Unit => τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)

theorem metricChart_holomorphic (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    ∀ i j, transition (metricChart B τ) i j ∈ complexGroupoid := by
  letI := fiberChartedSpace B τ
  letI := fiber_isManifold B τ hfirst hsecond
  have hbase (i : BaseMetricIndex X) :
      (restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i).lift_openEmbedding
        (metricExterior_openEmbedding B τ) ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    exact OpenGluing.lifted_subtype_mem_maximalAtlas complexGroupoid (metricExterior_subset B)
      B.metricExterior_nonempty B.exterior_nonempty (exterior_openEmbedding B τ) i.val
      (lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond i.val i.property)
  have hn : (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
      (neck_openEmbedding B τ) ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    apply complexGroupoid.subset_maximalAtlas
    exact Set.mem_range_self (Sum.inr ())
  have hm (i : BaseMetricIndex X ⊕ Unit) : metricChart B τ i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    cases i with
    | inl i => exact hbase i
    | inr u => exact hn
  intro i j
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hm i) (hm j)

end ArithCoh.Jorgenson.Degeneration.Plumbing
