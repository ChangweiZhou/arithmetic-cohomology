module

public import RequestProject.Archimedean.HilbertBasisHeatTraceCyclic

/-!
# Absolute diagonal independence for a self-adjoint Hilbert–Schmidt square

Unlike the finite-dimensional trace, the full-time heat diagonal in an
infinite Hilbert space requires actual half-time square summability.
The original cyclic-product diagonal theorem proves independence of
bases once BOTH such estimates are established. For a self-adjoint
half-time operator, the pre-existing adjoint Parseval theorem supplies
the second basis estimate from the first. Hence no independent
second-basis trace or arbitrary index equivalence is assumed.
-/

@[expose] public noncomputable section

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {ι κ E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Hilbert–Schmidt norm-squared of a genuinely self-adjoint
bounded operator is independent of the complete Hilbert basis. -/
theorem complexHilbertBasis_selfAdjoint_square_sum_transfer
    (b : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ E)
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (hb : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    Summable (fun j => ‖T (d j)‖ ^ 2) ∧
      (∑' j, ‖T (d j)‖ ^ 2) = ∑' i, ‖T (b i)‖ ^ 2 := by
  obtain ⟨hd, heq⟩ := complexHilbertBasis_adjoint_square_sum b d T hb
  rw [hT.adjoint_eq] at hd heq
  exact ⟨hd, heq⟩

/-- The actual full-time diagonal of a square of a self-adjoint
Hilbert–Schmidt operator is absolutely summable and invariant under
arbitrary changes of complete Hilbert basis. -/
theorem complexHilbertBasis_selfAdjoint_square_diagonal_independent
    (b : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ E)
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (hb : Summable (fun i => ‖T (b i)‖ ^ 2)) :
    Summable (fun i => ‖inner ℂ (b i) ((T.comp T) (b i))‖) ∧
      Summable (fun j => ‖inner ℂ (d j) ((T.comp T) (d j))‖) ∧
      (∑' i, inner ℂ (b i) ((T.comp T) (b i))) =
        ∑' j, inner ℂ (d j) ((T.comp T) (d j)) := by
  exact complexHilbertBasis_square_diagonal_independent b d T hb
    (complexHilbertBasis_selfAdjoint_square_sum_transfer b d T hT hb).1

end ArithCoh.Archimedean
