module

public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Tactic.Linarith

/-!
# Maximal adjoint-product graph of a complete diagonal operator

The intermediate vector is constructed in the
actual Hilbert space from its square-summable coordinates. No assumption
that the first-order operator maps its entire domain into its adjoint
domain is made. The final statement compares the full composition graph,
not merely its eigenvectors. Geometric spin-line specialization remains
separate and is not claimed by this file.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace ArithCoh.Jorgenson.ForwardHilbertDiagonal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem diagonalGraph_adjoint_complex (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    (diagonalGraph e μ).adjoint = diagonalGraph e (fun i => star (μ i)) := by
  apply Submodule.ext
  intro p
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h i
    have hi := h (e i) (μ i • e i) (diagonalGraph_basis_pair e μ i)
    simpa only [inner_smul_left] using (sub_eq_zero.mp hi).symm
  · intro hp a b hab
    rw [sub_eq_zero, ← e.tsum_inner_mul_inner b p.1,
      ← e.tsum_inner_mul_inner a p.2]
    apply tsum_congr
    intro i
    have hb : inner ℂ b (e i) = star (μ i) * inner ℂ a (e i) := by
      have h := congrArg (starRingEnd ℂ) (hab i)
      simpa only [map_mul, inner_conj_symm] using h
    rw [hb, hp i]
    ring

theorem diagonalOperator_adjoint_complex [CompleteSpace E]
    (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    (diagonalOperator e μ).adjoint =
      diagonalOperator e (fun i => star (μ i)) := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
    (diagonalOperator_dense_domain e μ),
    diagonalOperator_graph, diagonalGraph_adjoint_complex,
    diagonalOperator_graph]

/-- The reverse implication constructs the missing intermediate vector;
this is the maximal-domain step that eigenpair identities alone omit. -/
theorem diagonalGraph_star_mul_iff (e : HilbertBasis ι ℂ E) (μ : ι → ℂ)
    (x z : E) :
    (x, z) ∈ diagonalGraph e (fun i => star (μ i) * μ i) ↔
      ∃ y : E, (x, y) ∈ diagonalGraph e μ ∧
        (y, z) ∈ diagonalGraph e (fun i => star (μ i)) := by
  constructor
  · intro hz
    have hxsum : Summable (fun i => ‖e.repr x i‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp (e.repr x)).summable
        (show 0 < (2 : ENNReal).toReal by norm_num)
    have hzsum : Summable (fun i => ‖e.repr z i‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp (e.repr z)).summable
        (show 0 < (2 : ENNReal).toReal by norm_num)
    have hcoeff (i : ι) :
        e.repr z i = (star (μ i) * μ i) * e.repr x i := by
      simpa only [HilbertBasis.repr_apply_apply] using hz i
    have hbound (i : ι) :
        ‖μ i * e.repr x i‖ ^ 2 ≤ ‖e.repr x i‖ ^ 2 + ‖e.repr z i‖ ^ 2 := by
      rw [hcoeff]
      simp only [norm_mul, norm_star]
      nlinarith [sq_nonneg ((‖μ i‖ ^ 2 - 1) * ‖e.repr x i‖),
        sq_nonneg (‖μ i‖ * ‖e.repr x i‖)]
    have hy : Memℓp (fun i => μ i * e.repr x i) 2 := by
      apply memℓp_gen
      simpa [Real.rpow_two] using Summable.of_nonneg_of_le
        (fun i => sq_nonneg ‖μ i * e.repr x i‖) hbound (hxsum.add hzsum)
    let v : lp (fun _ : ι => ℂ) 2 := ⟨fun i => μ i * e.repr x i, hy⟩
    let y : E := e.repr.symm v
    have hey (i : ι) : e.repr y i = μ i * e.repr x i := by
      change e.repr (e.repr.symm v) i = _
      rw [e.repr.apply_symm_apply]
    refine ⟨y, ?_, ?_⟩
    · intro i
      simpa only [HilbertBasis.repr_apply_apply] using hey i
    · intro i
      change inner ℂ (e i) z = star (μ i) * inner ℂ (e i) y
      rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
        hey, hcoeff]
      ring
  · rintro ⟨y, hxy, hyz⟩ i
    rw [hyz i, hxy i]
    ring

/-- Closedness and genuine eigenpairs give the reverse graph inclusion;
the coefficient equations give the forward one. -/
theorem closedOperator_graph_eq_diagonal
    (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) (T : E →ₗ.[ℂ] E)
    (hclosed : T.IsClosed)
    (heigen : ∀ i, (e i, μ i • e i) ∈ T.graph)
    (hcoeff : ∀ p ∈ T.graph,
      ∀ i, inner ℂ (e i) p.2 = μ i * inner ℂ (e i) p.1) :
    T.graph = diagonalGraph e μ := by
  apply le_antisymm
  · intro p hp
    exact hcoeff p hp
  · rw [← diagonalGraph_finite_span_closure]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact heigen i
    · exact hclosed

/-- Full maximal Hilbert-adjoint composition, applicable to a separately
constructed closed geometric operator once its actual complete mode
family, eigenpairs and coefficient equations have been produced. -/
theorem closedOperator_adjoint_composition_graph [CompleteSpace E]
    (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) (T : E →ₗ.[ℂ] E)
    (hclosed : T.IsClosed)
    (heigen : ∀ i, (e i, μ i • e i) ∈ T.graph)
    (hcoeff : ∀ p ∈ T.graph,
      ∀ i, inner ℂ (e i) p.2 = μ i * inner ℂ (e i) p.1)
    (x z : E) :
    (∃ y : E, (x, y) ∈ T.graph ∧ (y, z) ∈ T.adjoint.graph) ↔
      (x, z) ∈ diagonalGraph e (fun i => star (μ i) * μ i) := by
  have hT : T = diagonalOperator e μ := by
    apply LinearPMap.eq_of_eq_graph
    rw [diagonalOperator_graph]
    exact closedOperator_graph_eq_diagonal e μ T hclosed heigen hcoeff
  simp only [hT, diagonalOperator_adjoint_complex, diagonalOperator_graph]
  exact (diagonalGraph_star_mul_iff e μ x z).symm

end ArithCoh.Jorgenson.ForwardHilbertDiagonal
