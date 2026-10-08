module

public import RequestProject.DRR.PairingMaps.Evaluation
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Dual evaluation and insertion cancellation after scalar extension

The dual/base-change equivalence for an invertible integral line is built
from its extended evaluation map. No integral free generator is assumed.
Both quotient comparisons and the complete cross-effect square use the
scalar extensions of the actual insertion maps. They require neither a
flat scalar extension nor integral free generators. No Hermitian or Quillen
norm formula is asserted.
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

/-- The tensor/base-change comparison on actual pure tensors. -/
@[simp] theorem distribBaseChange_tmul (s : S) (a : A) (c : C) :
    TensorProduct.AlgebraTensorModule.distribBaseChange R S A C
      (s ⊗ₜ[R] (a ⊗ₜ[R] c)) = (s ⊗ₜ[R] a) ⊗ₜ[S] (1 ⊗ₜ[R] c) := by
  rfl

/-- Tensor extension with the right-hand dual comparison retained. -/
def tensorDualExtension [Module.Invertible R B] :
    S ⊗[R] (A ⊗[R] Module.Dual R B) ≃ₗ[S]
      (S ⊗[R] A) ⊗[S] Module.Dual S (S ⊗[R] B) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S A (Module.Dual R B)).trans
    (TensorProduct.congr (LinearEquiv.refl S (S ⊗[R] A)) (dualExtension (M := B) S))

@[simp] theorem tensorDualExtension_tmul [Module.Invertible R B]
    (s : S) (a : A) (f : Module.Dual R B) :
    tensorDualExtension S (s ⊗ₜ[R] (a ⊗ₜ[R] f)) =
      (s ⊗ₜ[R] a) ⊗ₜ[S] dualExtension S (1 ⊗ₜ[R] f) := by
  simp only [tensorDualExtension, LinearEquiv.trans_apply, distribBaseChange_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

/-- Tensor extension with the left-hand dual comparison retained. -/
def dualTensorExtension [Module.Invertible R A] :
    S ⊗[R] (Module.Dual R A ⊗[R] B) ≃ₗ[S]
      Module.Dual S (S ⊗[R] A) ⊗[S] (S ⊗[R] B) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S (Module.Dual R A) B).trans
    (TensorProduct.congr (dualExtension (M := A) S) (LinearEquiv.refl S (S ⊗[R] B)))

@[simp] theorem dualTensorExtension_tmul [Module.Invertible R A]
    (s : S) (f : Module.Dual R A) (b : B) :
    dualTensorExtension S (s ⊗ₜ[R] (f ⊗ₜ[R] b)) =
      dualExtension S (s ⊗ₜ[R] f) ⊗ₜ[S] (1 ⊗ₜ[R] b) := by
  simp only [dualTensorExtension, LinearEquiv.trans_apply, distribBaseChange_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

/-- Positive quotient cancellation commutes with every commutative scalar
extension, including nonflat ones. The dual of the integral line is compared
by its extended evaluation map; an integral free generator is not required. -/
theorem quotient_baseChange [Module.Invertible R A]
    (i : A ⊗[R] C ≃ₗ[R] B) :
    (dualTensorExtension S).trans (quotient (extendedInsertion S i)) =
      LinearEquiv.baseChange R S _ _ (quotient i) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.coe_toLinearMap, TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul f y =>
    obtain ⟨z, rfl⟩ := i.surjective y
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, TensorProduct.tmul_zero]
    | add x y hx hy =>
      simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
    | tmul a c =>
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        dualTensorExtension_tmul, LinearEquiv.baseChange_tmul, quotient_tmul_insert]
      have hi : (1 : S) ⊗ₜ[R] i (a ⊗ₜ[R] c) =
          extendedInsertion S i (((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] (1 ⊗ₜ[R] c)) := by
        rw [extendedInsertion_tmul, one_mul]
      rw [hi, quotient_tmul_insert, dualExtension_tmul_apply, mul_one]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      rw [mul_comm]

variable {D E F : Type*}
  [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Scalar extension of the whole cross-effect source, with both dual
comparisons explicit. -/
def crossEffectExtension [Module.Invertible R B] [Module.Invertible R D] :
    S ⊗[R] CrossEffectLine R A B D E ≃ₗ[S]
      CrossEffectLine S (S ⊗[R] A) (S ⊗[R] B) (S ⊗[R] D) (S ⊗[R] E) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R S
    (A ⊗[R] Module.Dual R B) (Module.Dual R D ⊗[R] E)).trans
      (TensorProduct.congr (tensorDualExtension S) (dualTensorExtension S))

@[simp] theorem crossEffectExtension_tmul
    [Module.Invertible R B] [Module.Invertible R D]
    (s : S) (x : A ⊗[R] Module.Dual R B) (y : Module.Dual R D ⊗[R] E) :
    crossEffectExtension S (s ⊗ₜ[R] (x ⊗ₜ[R] y)) =
      tensorDualExtension S (s ⊗ₜ[R] x) ⊗ₜ[S] dualTensorExtension S (1 ⊗ₜ[R] y) := by
  rfl

/-- The complete actual cross-effect map commutes with scalar extension.
The two cancellation components, both dual comparisons, and their tensor
ordering are retained. This is an equality of linear equivalences, without
any assumed metric or geometric realization. -/
theorem crossEffect_baseChange
    [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : D ⊗[R] F ≃ₗ[R] E) :
    (crossEffectExtension (A := A) (B := B) (D := D) (E := E) S).trans
        (crossEffect (extendedInsertion S i) (extendedInsertion S j)) =
      (LinearEquiv.baseChange R S _ _ (crossEffect i j)).trans
        (dualTensorExtension S) := by
  have hi : (tensorDualExtension S).trans (quotientDual (extendedInsertion S i)) =
      (LinearEquiv.baseChange R S _ _ (quotientDual i)).trans (dualExtension (M := C) S) :=
    quotientDual_baseChange S i
  have hj := quotient_baseChange S j
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro s z
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.coe_toLinearMap, TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul x y =>
    have hx := DFunLike.congr_fun hi (s ⊗ₜ[R] x)
    have hy := DFunLike.congr_fun hj ((1 : S) ⊗ₜ[R] y)
    change quotientDual (extendedInsertion S i) (tensorDualExtension S (s ⊗ₜ[R] x)) =
      dualExtension S (s ⊗ₜ[R] quotientDual i x) at hx
    change quotient (extendedInsertion S j) (dualTensorExtension S ((1 : S) ⊗ₜ[R] y)) =
      (1 : S) ⊗ₜ[R] quotient j y at hy
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      crossEffectExtension_tmul, TensorProduct.congr_tmul,
      crossEffect, LinearEquiv.baseChange_tmul, dualTensorExtension_tmul]
    rw [hx, hy]

end ArithCoh.DRR.PairingMaps
