module

public import RequestProject.Jorgenson.Degeneration.PlumbingCompactness
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Charts on the constructed plumbing fibers

The base charts restrict to the exterior and lift through its open embedding.
The complex coordinate on the neck lifts through its own open embedding.
Together these give a genuine `ChartedSpace ℂ` on the compact Hausdorff
quotient. Holomorphic compatibility (`IsManifold` over ℂ) is not asserted
here; it requires compatibility of the marked coordinate charts with the
complex structure of the fixed base.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- Base charts and the neck chart, lifted to open sets of the quotient. -/
def fiberChart (B : BaseCharts X) (τ : Parameter) :
    B.exterior ⊕ Unit → OpenPartialHomeomorph (Fiber B τ) ℂ
  | .inl x => ((chartAt ℂ (x : X)).subtypeRestr B.exterior_nonempty).lift_openEmbedding
      (exterior_openEmbedding B τ)
  | .inr _ => (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
      (neck_openEmbedding B τ)

theorem fiber_chart_cover (B : BaseCharts X) (τ : Parameter) (p : Fiber B τ) :
    ∃ i, p ∈ (fiberChart B τ i).source := by
  rcases fiber_cover B τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · refine ⟨Sum.inl x, ?_⟩
    rw [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨x, ?_, rfl⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_chart_source ℂ (x : X)
  · refine ⟨Sum.inr (), ?_⟩
    rw [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨z, Set.mem_univ _, rfl⟩

/-- An actual charted-space structure on the compact Hausdorff plumbing fiber. -/
def fiberChartedSpace (B : BaseCharts X) (τ : Parameter) : ChartedSpace ℂ (Fiber B τ) where
  atlas := Set.range (fiberChart B τ)
  chartAt p := fiberChart B τ (fiber_chart_cover B τ p).choose
  mem_chart_source p := (fiber_chart_cover B τ p).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

/-- Compactness and the explicit complex-coordinate atlas imply second
countability of the topological surface. -/
theorem fiberSecondCountable [CompactSpace X] (B : BaseCharts X) (τ : Parameter) :
    SecondCountableTopology (Fiber B τ) := by
  letI := fiberChartedSpace B τ
  exact ChartedSpace.secondCountable_of_sigmaCompact ℂ (Fiber B τ)

end ArithCoh.Jorgenson.Degeneration.Plumbing
