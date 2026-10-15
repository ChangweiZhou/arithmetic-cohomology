module

public import Mathlib.RingTheory.TensorProduct.Maps

/-! Scalar extension of the original insertion and its exact pure-tensor formula. -/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.DRR.PairingMaps
variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {A B C : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The line insertion over `S` is the scalar extension of the original
integral map, using the canonical tensor/base-change comparison. -/
def extendedInsertion (i : A ⊗[R] C ≃ₗ[R] B) :
    (S ⊗[R] A) ⊗[S] (S ⊗[R] C) ≃ₗ[S] S ⊗[R] B :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S A C).symm.trans
    (LinearEquiv.baseChange R S _ _ i)

@[simp] theorem extendedInsertion_tmul (i : A ⊗[R] C ≃ₗ[R] B)
    (s t : S) (a : A) (c : C) :
    extendedInsertion S i ((s ⊗ₜ[R] a) ⊗ₜ[S] (t ⊗ₜ[R] c)) =
      (s * t) ⊗ₜ[R] i (a ⊗ₜ[R] c) := by
  change (t * s) ⊗ₜ[R] i (a ⊗ₜ[R] c) = _
  rw [mul_comm]

end ArithCoh.DRR.PairingMaps
