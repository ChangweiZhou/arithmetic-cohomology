module

public import RequestProject.Jorgenson.Degeneration.SpinRadialTestFactor
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-! # The closed actual spin radial factor

The graph is the closure in L²×L² of the literal compact smooth spin factor.
Its weak identity follows from actual integration by parts. Density of the
original test space proves this relation is single-valued, hence defines a
closed densely defined operator agreeing with the original differential.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

def factorTestGraph : RadialTest →ₗ[ℂ] RadialL2 × RadialL2 :=
  testL2Linear.prod (testL2Linear.comp (testFactor ℓ k hℓ))

def factorClosedGraph : Submodule ℂ (RadialL2 × RadialL2) :=
  (LinearMap.range (factorTestGraph ℓ k hℓ)).topologicalClosure

theorem factorClosedGraph_weak_identity {p : RadialL2 × RadialL2}
    (hp : p ∈ factorClosedGraph ℓ k hℓ) (t : RadialTest) :
    ⟪p.2, testL2 t⟫_ℂ = ⟪p.1, testL2 (testAdjoint ℓ k hℓ t)⟫_ℂ := by
  have hc : IsClosed {q : RadialL2 × RadialL2 |
      ⟪q.2, testL2 t⟫_ℂ = ⟪q.1, testL2 (testAdjoint ℓ k hℓ t)⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply (closure_minimal ?_ hc) hp
  rintro _ ⟨f, rfl⟩
  exact testFactor_formalAdjoint ℓ k hℓ f t

theorem factorClosedGraph_zero {v : RadialL2}
    (hv : ((0 : RadialL2), v) ∈ factorClosedGraph ℓ k hℓ) : v = 0 := by
  apply radialL2_eq_zero_of_test_inner
  intro t
  simpa only [inner_zero_left] using factorClosedGraph_weak_identity ℓ k hℓ hv t

/-- The operator is constructed from its actual original test-graph closure. -/
def closedFactor : RadialL2 →ₗ.[ℂ] RadialL2 := (factorClosedGraph ℓ k hℓ).toLinearPMap

theorem closedFactor_graph : (closedFactor ℓ k hℓ).graph = factorClosedGraph ℓ k hℓ := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x, y⟩ hp hx
  change x = 0 at hx
  subst x
  exact factorClosedGraph_zero ℓ k hℓ hp

theorem closedFactor_isClosed : (closedFactor ℓ k hℓ).IsClosed := by
  rw [LinearPMap.IsClosed, closedFactor_graph]
  exact (LinearMap.range (factorTestGraph ℓ k hℓ)).isClosed_topologicalClosure

theorem factorTestGraph_mem (f : RadialTest) :
    (testL2 f, testL2 (testFactor ℓ k hℓ f)) ∈ factorClosedGraph ℓ k hℓ :=
  (LinearMap.range (factorTestGraph ℓ k hℓ)).le_topologicalClosure ⟨f, rfl⟩

theorem testL2_mem_closedFactorDomain (f : RadialTest) :
    testL2 f ∈ (closedFactor ℓ k hℓ).domain := by
  have hg := factorTestGraph_mem ℓ k hℓ f
  rw [← closedFactor_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, _⟩ := hg
  change (g : RadialL2) = testL2 f at hgf
  rw [← hgf]
  exact g.property

theorem closedFactor_denseDomain : Dense ((closedFactor ℓ k hℓ).domain : Set RadialL2) := by
  apply denseRange_testL2.mono
  rintro _ ⟨f, rfl⟩
  exact testL2_mem_closedFactorDomain ℓ k hℓ f

theorem closedFactor_onTest (f : RadialTest) :
    closedFactor ℓ k hℓ ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩ =
      testL2 (testFactor ℓ k hℓ f) := by
  have hg := factorTestGraph_mem ℓ k hℓ f
  rw [← closedFactor_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, hgδ⟩ := hg
  change (g : RadialL2) = testL2 f at hgf
  have he : g = ⟨testL2 f, testL2_mem_closedFactorDomain ℓ k hℓ f⟩ := Subtype.ext hgf
  rw [← he]
  exact hgδ

/-- Its actual Hilbert adjoint is closed by the proved dense original domain. -/
theorem closedFactor_adjoint_isClosed : (closedFactor ℓ k hℓ).adjoint.IsClosed :=
  LinearPMap.adjoint_isClosed (closedFactor_denseDomain ℓ k hℓ)

end ArithCoh.Jorgenson.Degeneration.Spin
