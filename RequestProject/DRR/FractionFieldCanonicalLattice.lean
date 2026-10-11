module

public import RequestProject.DRR.FractionFieldSteinitzTransport
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Genuine change-of-fraction-field on the canonical Steinitz lattice

Let `e : K ≃ₐ[R] L` be an *actual* algebra equivalence.
There is a canonical `R`-linear tensor equivalence

  K ⊗[R] T ≃ₗ[R] L ⊗[R] T

induced by `e` on the first factor and identity on the original
finite module `T`.

The canonical Steinitz lattice is the image of the original map
`t ↦ 1 ⊗ t`, not an arbitrarily chosen lattice. We prove its
exact image under this tensor equivalence is the *same* canonical
lattice over L. In particular the equality holds for torsionful
T and needs no base-change hypotheses on H¹ or projectivity.

This is the first genuinely map-level portion of the remaining
fraction-field independence theorem. It is not yet the determinant
ideal equation: the tensor comparison is semilinear with respect to
different scalar fields, and transporting the chosen generic-fibre
bases requires a separate coefficient/determinant calculation.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.FractionFieldCanonicalLattice

variable {R K L : Type*} [CommRing R]
    [Field K] [Algebra R K] [Field L] [Algebra R L]
    (T : Type*) [AddCommGroup T] [Module R T]

/-- The concrete algebra-compatible `R`-linear equivalence on the
two generic-fibre tensor products. The map is the previously
constructed `LinearEquiv.rTensor`, rather than a chosen vector-space
equivalence after bases. -/
noncomputable def genericTensorEquiv (e : K ≃ₐ[R] L) :
    K ⊗[R] T ≃ₗ[R] L ⊗[R] T :=
  LinearEquiv.rTensor T e.toLinearEquiv

/-- On original pure tensors the comparison is precisely
`k ⊗ t ↦ e(k) ⊗ t`. -/
@[simp] theorem genericTensorEquiv_tmul (e : K ≃ₐ[R] L)
    (k : K) (t : T) :
    genericTensorEquiv T e (k ⊗ₜ[R] t) = e k ⊗ₜ[R] t := by
  exact LinearEquiv.rTensor_tmul T e.toLinearEquiv t k

/-- **Actual canonical-lattice transport.** The image of
`canLattice R K T` under the concrete tensor equivalence
is exactly `canLattice R L T`; every element of the first lattice
is `1 ⊗ t`, and the equivalence maps it to `1 ⊗ t`.

This is an unconditional theorem for *every* original module T,
including nonprojective modules and degree-one torsion. -/
theorem genericTensorEquiv_canLattice (e : K ≃ₐ[R] L) :
    (canLattice R K T).map (genericTensorEquiv T e).toLinearMap =
      canLattice R L T := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simp [genericTensorEquiv, canLattice]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, by simp [genericTensorEquiv, canLattice]⟩

/-- Restricting the genuine tensor comparison produces the actual
R-linear equivalence of Steinitz lattices. No independent algebraic
identity or Picard comparison is assumed. -/
noncomputable def canonicalLatticeEquiv (e : K ≃ₐ[R] L) :
    (canLattice R K T) ≃ₗ[R] (canLattice R L T) :=
  (genericTensorEquiv T e).ofSubmodules
    (canLattice R K T) (canLattice R L T)
    (genericTensorEquiv_canLattice T e)

end ArithCoh.DRR.FractionFieldCanonicalLattice
