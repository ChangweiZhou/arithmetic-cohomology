module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Scalar extension of the actual finite-algebra norm

The finite norm is the determinant of multiplication. Scalar extension
commutes with multiplication and its determinant, so the norm coefficients
of frame changes extend by the given algebra map. This is the scalar
compatibility needed for gluing the local finite norm square.

This source is pending a separate focused kernel check.
-/

@[expose] public section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Module.Free R B] [Module.Finite R B]

/-- Scalar extension of the actual multiplication determinant. No norm
comparison is supplied as a hypothesis, and the base need not be a field. -/
theorem norm_scalarExtension (b : B) :
    Algebra.norm S ((1 : S) ⊗ₜ[R] b) = algebraMap R S (Algebra.norm R b) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, ← Algebra.baseChange_lmul,
    LinearMap.det_baseChange]

end ArithCoh.Mumford.FiniteNormSquare
