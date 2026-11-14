module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.Ring

/-!
# Closed diagonal graphs from complete Hilbert bases

UNCOMPILED CANDIDATE. This constructs the full graph domain and proves
that finite combinations of actual eigenpairs are a graph core. It does
not identify any geometric differential operator by definition. That
requires a separate equality of its finite-mode graph with this span.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHilbertDiagonal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coordinate equations defining the maximal diagonal graph. -/
def diagonalGraph (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) : Submodule ℂ (E × E) where
  carrier := {p | ∀ i, inner ℂ (e i) p.2 = μ i * inner ℂ (e i) p.1}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq i
    change inner ℂ (e i) (p.2 + q.2) = μ i * inner ℂ (e i) (p.1 + q.1)
    simp only [inner_add_right, hp i, hq i, mul_add]
  smul_mem' := by
    intro c p hp i
    change inner ℂ (e i) (c • p.2) = μ i * inner ℂ (e i) (c • p.1)
    simp only [inner_smul_right, hp i]
    ring

/-- The full diagonal graph is closed, with no boundedness assumption on μ. -/
theorem diagonalGraph_isClosed (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    IsClosed (diagonalGraph e μ : Set (E × E)) := by
  change IsClosed {p : E × E | ∀ i, inner ℂ (e i) p.2 = μ i * inner ℂ (e i) p.1}
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_eq ((innerSL ℂ (e i)).continuous.comp continuous_snd)
    (continuous_const.mul ((innerSL ℂ (e i)).continuous.comp continuous_fst))

/-- Completeness of the basis makes the graph single-valued. -/
theorem diagonalGraph_zero_fst (e : HilbertBasis ι ℂ E) (μ : ι → ℂ)
    (p : E × E) (hp : p ∈ diagonalGraph e μ) (hzero : p.1 = 0) : p.2 = 0 := by
  apply e.repr.injective
  apply lp.ext
  funext i
  simpa only [HilbertBasis.repr_apply_apply, hzero, inner_zero_right, mul_zero]
    using hp i

/-- Every actual basis vector supplies its diagonal eigenpair. -/
theorem diagonalGraph_basis_pair (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) (i : ι) :
    (e i, μ i • e i) ∈ diagonalGraph e μ := by
  classical
  intro j
  simp only [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
  by_cases h : j = i <;> simp [h]

/-- The coordinate graph defines a genuine, possibly unbounded partial operator. -/
def diagonalOperator (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) : E →ₗ.[ℂ] E :=
  (diagonalGraph e μ).toLinearPMap

theorem diagonalOperator_graph (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    (diagonalOperator e μ).graph = diagonalGraph e μ :=
  (diagonalGraph e μ).toLinearPMap_graph_eq (diagonalGraph_zero_fst e μ)

theorem diagonalOperator_isClosed (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    (diagonalOperator e μ).IsClosed := by
  rw [LinearPMap.IsClosed, diagonalOperator_graph]
  exact diagonalGraph_isClosed e μ

/-- The domain contains the dense span of the complete basis. -/
theorem diagonalOperator_dense_domain (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    Dense ((diagonalOperator e μ).domain : Set E) := by
  have hs : Submodule.span ℂ (Set.range e) ≤ (diagonalOperator e μ).domain := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearPMap.mem_domain_of_mem_graph (y := μ i • e i)
    rw [diagonalOperator_graph]
    exact diagonalGraph_basis_pair e μ i
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span).mono hs

/-- Finite eigenpair combinations are dense in the full graph, including its
operator value. Thus the maximal graph is exactly the finite-mode closure. -/
theorem diagonalGraph_finite_span_closure (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    (Submodule.span ℂ (Set.range (fun i => (e i, μ i • e i)))).topologicalClosure =
      diagonalGraph e μ := by
  classical
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact diagonalGraph_basis_pair e μ i
    · exact diagonalGraph_isClosed e μ
  · intro p hp
    have hsum := (e.hasSum_repr p.1).prodMk (e.hasSum_repr p.2)
    have hc (i : ι) : e.repr p.2 i = μ i * e.repr p.1 i := by
      simpa only [HilbertBasis.repr_apply_apply] using hp i
    apply mem_closure_of_tendsto hsum
    apply Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro i _
    have hi : (e.repr p.1 i • e i, e.repr p.2 i • e i) =
        e.repr p.1 i • (e i, μ i • e i) := by
      rw [hc i]
      apply Prod.ext
      · rfl
      · change (μ i * e.repr p.1 i) • e i = e.repr p.1 i • (μ i • e i)
        rw [smul_smul, mul_comm]
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end ArithCoh.Jorgenson.ForwardHilbertDiagonal
