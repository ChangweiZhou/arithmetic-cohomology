module

public import RequestProject.Mumford.FiniteTensorExteriorBaseChange

/-!
# Exact coordinates of tensor determinant scalar extension

The genuine exterior tensor transport preserves the original determinant
coordinates through the ring homomorphism. Consequently the actual map
normalized by two pairs of determinant coordinates commutes with scalar
extension. This is used for the framed finite norm square, before removing
its auxiliary frames and attaching the geometric coefficient modules.

This source is pending a focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R S M N U V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] {n : ℕ}

/-- Exact determinant coordinates on every scalar-extended tensor. -/
theorem finiteTensorExteriorBaseChange_coordinate
    (b : Module.Basis (Fin n) R M) (c : Module.Basis (Fin n) R N)
    (s : S) (z : (⋀[R]^n M) ⊗[R] (⋀[R]^n N)) :
    tensorDetCoordinate (b.baseChange S) (c.baseChange S)
        (finiteTensorExteriorBaseChange b c (s ⊗ₜ[R] z)) =
      s * algebraMap R S (tensorDetCoordinate b c z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearEquiv.map_zero,
        LinearEquiv.map_zero, map_zero, mul_zero]
  | add z w hz hw =>
      simp only [TensorProduct.tmul_add, map_add, hz, hw, mul_add]
  | tmul x y =>
      rw [finiteTensorExteriorBaseChange_tmul, tensorDetCoordinate_tmul,
        finiteExteriorBaseChange_coordinate, finiteExteriorBaseChange_coordinate,
        tensorDetCoordinate_tmul, map_mul, one_mul, mul_assoc]

/-- Scalar extension of the actual coordinate-normalized map between two
tensor products of determinant lines. -/
theorem finiteTensorExteriorBaseChange_coordinateSquare
    (b : Module.Basis (Fin n) R M) (c : Module.Basis (Fin n) R N)
    (d : Module.Basis (Fin n) R U) (e : Module.Basis (Fin n) R V) :
    (LinearEquiv.baseChange R S _ _
        ((tensorDetCoordinate b c).trans (tensorDetCoordinate d e).symm)).trans
          (finiteTensorExteriorBaseChange d e) =
      (finiteTensorExteriorBaseChange b c).trans
        ((tensorDetCoordinate (b.baseChange S) (c.baseChange S)).trans
          (tensorDetCoordinate (d.baseChange S) (e.baseChange S)).symm) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s z
  apply (tensorDetCoordinate (d.baseChange S) (e.baseChange S)).injective
  change tensorDetCoordinate (d.baseChange S) (e.baseChange S)
      (finiteTensorExteriorBaseChange d e
        (s ⊗ₜ[R] ((tensorDetCoordinate d e).symm (tensorDetCoordinate b c z)))) =
    tensorDetCoordinate (d.baseChange S) (e.baseChange S)
      ((tensorDetCoordinate (d.baseChange S) (e.baseChange S)).symm
        (tensorDetCoordinate (b.baseChange S) (c.baseChange S)
          (finiteTensorExteriorBaseChange b c (s ⊗ₜ[R] z))))
  rw [LinearEquiv.apply_symm_apply, finiteTensorExteriorBaseChange_coordinate,
    LinearEquiv.apply_symm_apply, finiteTensorExteriorBaseChange_coordinate]

end ArithCoh.Mumford.FiniteNormSquare
