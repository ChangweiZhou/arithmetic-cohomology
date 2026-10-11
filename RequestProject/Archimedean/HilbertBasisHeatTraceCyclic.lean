module

public import RequestProject.Archimedean.HilbertBasisCyclicProductDiagonal

/-!
# Cyclic half-time square and basis-independent heat trace

This is a direct specialization of the EXISTING, kernel-checked cyclic
diagonal theorem for two Hilbert--Schmidt bounded maps. It is independent
of trace-class library interfaces, new axioms, or a bijection between
Hilbert-basis index types.

For an operator T with square-summable action on BOTH complete Hilbert
bases, its composite T ∘ T has the same summable diagonal in either basis.
The arithmetic-curve producer applies this to actual geometric heat at
half time, then identifies the two diagonal coefficients spectrally.
-/

@[expose] public noncomputable section

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {ι κ E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A single actual bounded half-time heat operator has identical
absolutely convergent full-time diagonals in any two Hilbert bases
on which its half-time square sums converge. -/
theorem complexHilbertBasis_square_diagonal_independent
    (b : HilbertBasis ι ℂ E) (d : HilbertBasis κ ℂ E)
    (T : E →L[ℂ] E)
    (hb : Summable (fun i => ‖T (b i)‖ ^ 2))
    (hd : Summable (fun j => ‖T (d j)‖ ^ 2)) :
    Summable (fun i => ‖inner ℂ (b i) ((T.comp T) (b i))‖) ∧
      Summable (fun j => ‖inner ℂ (d j) ((T.comp T) (d j))‖) ∧
      (∑' i, inner ℂ (b i) ((T.comp T) (b i))) =
        ∑' j, inner ℂ (d j) ((T.comp T) (d j)) := by
  exact complexHilbertBasis_cyclic_product_diagonal b d T T hb hd

end ArithCoh.Archimedean
