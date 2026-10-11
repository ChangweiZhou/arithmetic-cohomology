module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Equality of bounded operators on a complete Hilbert basis

The Hilbert basis can have an infinite or non-countable index type; the
actual reconstruction has a HasSum certificate. Every continuous linear
operator commutes with this genuine summation. Therefore checking each
basis vector is sufficient for equality of bounded operators.

No finite-dimensional truncation, chosen basis-index bijection or
new density hypothesis is introduced.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {ι E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Two continuous linear operators agreeing on the actual Hilbert basis
agree everywhere, by transport of the complete Hilbert-series expansion.
The index need not be finite or countable. -/
theorem continuousLinearMap_eq_of_hilbertBasis
    (b : HilbertBasis ι ℂ E) (A B : E →L[ℂ] E)
    (h : ∀ i, A (b i) = B (b i)) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro x
  have hA : HasSum (fun i => b.repr x i • A (b i)) (A x) := by
    simpa only [map_smul] using A.hasSum (b.hasSum_repr x)
  have hB : HasSum (fun i => b.repr x i • B (b i)) (B x) := by
    simpa only [map_smul] using B.hasSum (b.hasSum_repr x)
  have hcoeff :
      (fun i => b.repr x i • A (b i)) =
        (fun i => b.repr x i • B (b i)) := by
    funext i
    rw [h i]
  rw [hcoeff] at hA
  exact hA.unique hB

end ArithCoh.Archimedean
