module

public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Self-adjointness of the actual maximal real diagonal graph

UNCOMPILED CANDIDATE. The domain is the closed graph constructed from
the complete basis, not a hypothesis asserting self-adjointness.
-/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace ArithCoh.Jorgenson.ForwardHilbertDiagonal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Reality of the multiplier makes the maximal coordinate graph equal
to its adjoint graph. Completeness supplies the reverse inclusion. -/
theorem diagonalGraph_adjoint_real (e : HilbertBasis ι ℂ E) (eigenvalue : ι → ℝ) :
    (diagonalGraph e (fun i => (eigenvalue i : ℂ))).adjoint =
      diagonalGraph e (fun i => (eigenvalue i : ℂ)) := by
  apply Submodule.ext
  intro p
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro h i
    have hi := h (e i) ((eigenvalue i : ℂ) • e i)
      (diagonalGraph_basis_pair e (fun j => (eigenvalue j : ℂ)) i)
    simpa only [inner_smul_left, Complex.conj_ofReal] using (sub_eq_zero.mp hi).symm
  · intro hp a b hab
    rw [sub_eq_zero, ← e.tsum_inner_mul_inner b p.1,
      ← e.tsum_inner_mul_inner a p.2]
    apply tsum_congr
    intro i
    have hb : inner ℂ b (e i) = (eigenvalue i : ℂ) * inner ℂ a (e i) := by
      have h := congrArg (starRingEnd ℂ) (hab i)
      simpa only [map_mul, Complex.conj_ofReal, inner_conj_symm] using h
    rw [hb, hp i]
    ring

/-- The densely defined closed operator is self-adjoint for real multipliers. -/
theorem diagonalOperator_selfAdjoint [CompleteSpace E]
    (e : HilbertBasis ι ℂ E) (eigenvalue : ι → ℝ) :
    IsSelfAdjoint (diagonalOperator e (fun i => (eigenvalue i : ℂ))) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
    (diagonalOperator_dense_domain e (fun i => (eigenvalue i : ℂ))),
    diagonalOperator_graph, diagonalGraph_adjoint_real]

end ArithCoh.Jorgenson.ForwardHilbertDiagonal
