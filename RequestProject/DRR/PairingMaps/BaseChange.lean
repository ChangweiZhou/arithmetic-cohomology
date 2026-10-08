module

public import RequestProject.DRR.PairingMaps.Evaluation
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Dual evaluation and insertion cancellation after scalar extension

The dual/base-change equivalence for an invertible integral line is built
from its extended evaluation map. No integral free generator is assumed.
The quotient-dual comparison uses the scalar extension of the actual
insertion map. It asserts no Hermitian or Quillen norm formula.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {A B C M : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]

/-- Extend the actual evaluation isomorphism before currying it. -/
def extendedEvaluation [Module.Invertible R M] :
    (S ⊗[R] Module.Dual R M) ⊗[S] (S ⊗[R] M) ≃ₗ[S] S :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S (Module.Dual R M) M).symm.trans
    ((LinearEquiv.baseChange R S _ _ (Module.Invertible.linearEquiv R M)).trans
      (TensorProduct.AlgebraTensorModule.rid R S S))

/-- Invertibility supplies the dual comparison even when the integral line
has no global free generator. -/
def dualExtension [Module.Invertible R M] :
    S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S (S ⊗[R] M) :=
  Module.Invertible.linearEquivDual (extendedEvaluation (M := M) S)

@[simp] theorem dualExtension_tmul_apply [Module.Invertible R M]
    (s t : S) (f : Module.Dual R M) (m : M) :
    dualExtension S (s ⊗ₜ[R] f) (t ⊗ₜ[R] m) = s * t * algebraMap R S (f m) := by
  change (f m) • (t * s) = _
  rw [Algebra.smul_def]
  ring

/-- The constructed equivalence agrees with the independently defined
ordinary dual base-change map on every integral functional. -/
theorem dualExtension_one_tmul [Module.Invertible R M] (f : Module.Dual R M) :
    dualExtension S (1 ⊗ₜ[R] f) = Module.Dual.baseChange S f := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro t m
  rw [dualExtension_tmul_apply, one_mul, Module.Dual.baseChange_apply_tmul]
  rw [Algebra.smul_def]
  ring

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

/-- Scalar extension followed by actual dual evaluation commutes with
cancellation of the insertion. Both inverse/dual conventions are retained. -/
theorem quotientDual_baseChange [Module.Invertible R B] [Module.Invertible R C]
    (i : A ⊗[R] C ≃ₗ[R] B) :
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S A (Module.Dual R B)).trans
      (TensorProduct.congr (LinearEquiv.refl S (S ⊗[R] A)) (dualExtension (M := B) S))).trans
        (quotientDual (extendedInsertion S i)) =
      (LinearEquiv.baseChange R S _ _ (quotientDual i)).trans (dualExtension (M := C) S) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul a b =>
    apply TensorProduct.AlgebraTensorModule.ext
    intro t c
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.distribBaseChange, LinearEquiv.symm_trans_apply,
      TensorProduct.AlgebraTensorModule.assoc_symm_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      quotientDual_tmul_apply, extendedInsertion_tmul, dualExtension_tmul_apply,
      LinearEquiv.baseChange_tmul]
    ring

end ArithCoh.DRR.PairingMaps
