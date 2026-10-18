module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The actual underlying module of a scalar-extended algebra module

For R-algebras B and S and a B-module P, the underlying S-module of
(S tensor_R B) tensor_B P is canonically S tensor_R P. The comparison
is built from the actual tensor interchange and cancellation maps and
retains its formula on pure tensors. This is needed to identify the
scalar-extended finite-algebra norm square with original R-module
determinant base change.

This source is pending a focused kernel check.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R S B P : Type*} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The actual tensor cancellation, first as an R-linear equivalence. -/
def algebraModuleBaseChangeLinear :
    ((S ⊗[R] B) ⊗[B] P) ≃ₗ[R] S ⊗[R] P :=
  (((TensorProduct.comm B (S ⊗[R] B) P).trans
    ((TensorProduct.congr (LinearEquiv.refl B P)
      (Algebra.TensorProduct.commRight R B S).symm.toLinearEquiv).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B P S))).restrictScalars R).trans
        (TensorProduct.comm R P S)

/-- The comparison is the universal multiplication action on coefficients. -/
@[simp] theorem algebraModuleBaseChangeLinear_tmul (s : S) (b : B) (p : P) :
    algebraModuleBaseChangeLinear ((s ⊗ₜ[R] b) ⊗ₜ[B] p) =
      s ⊗ₜ[R] (b • p) := rfl

/-- The same actual map is S-linear; no comparison map or scalar
compatibility is assumed as input. -/
def algebraModuleBaseChange :
    ((S ⊗[R] B) ⊗[B] P) ≃ₗ[S] S ⊗[R] P where
  __ := (algebraModuleBaseChangeLinear (R := R) (S := S) (B := B) (P := P)).toAddEquiv
  map_smul' s z := by
    change algebraModuleBaseChangeLinear (s • z) =
      s • algebraModuleBaseChangeLinear z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [smul_add, map_add, hz, hw]
    | tmul x p =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
          simp only [TensorProduct.add_tmul, smul_add, map_add, hx, hy]
      | tmul a b =>
          simp only [TensorProduct.smul_tmul', algebraModuleBaseChangeLinear_tmul]

/-- Pure-tensor normalization of the genuine S-linear comparison. -/
@[simp] theorem algebraModuleBaseChange_tmul (s : S) (b : B) (p : P) :
    algebraModuleBaseChange ((s ⊗ₜ[R] b) ⊗ₜ[B] p) =
      s ⊗ₜ[R] (b • p) := rfl

/-- The inverse is the actual extension of a vector by the unit of B. -/
@[simp] theorem algebraModuleBaseChange_symm_tmul (s : S) (p : P) :
    (algebraModuleBaseChange (B := B)).symm (s ⊗ₜ[R] p) =
      (s ⊗ₜ[R] (1 : B)) ⊗ₜ[B] p := by
  apply (algebraModuleBaseChange (R := R) (S := S) (B := B) (P := P)).injective
  simp only [LinearEquiv.apply_symm_apply, algebraModuleBaseChange_tmul, one_smul]

end ArithCoh.Mumford.FiniteNormSquare
