module

public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Direct generic base change into the fixed reference field. The coefficient
change square compares actual maps, without transporting a module action or
choosing a new reference basis. Verification status is recorded separately. -/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {R S F K M N : Type*}
  [CommRing R] [CommRing S] [Field F] [Field K]
  [Algebra R S] [Algebra S F] [Algebra S K] [Algebra R K]
  [IsScalarTower R S K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- Extend the actual integral comparison directly to the fixed field K. -/
noncomputable def integralGenericKEquiv (e : (S ⊗[R] M) ≃ₗ[S] N) :
    (K ⊗[S] N) ≃ₗ[K] (K ⊗[R] M) :=
  (LinearEquiv.baseChange S K _ _ e.symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K M)

/-- Exact coefficient formula in the original integral reference module. -/
theorem integralGenericKEquiv_tmul_integral
    (e : (S ⊗[R] M) ≃ₗ[S] N) (x : K) (r : S) (m : M) :
    integralGenericKEquiv e (x ⊗ₜ[S] e (r ⊗ₜ[R] m)) =
      (r • x) ⊗ₜ[R] m := by
  simp only [integralGenericKEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]

/-- The unchanged integral section has coefficient one. -/
theorem integralGenericKEquiv_one
    (e : (S ⊗[R] M) ≃ₗ[S] N) (m : M) :
    integralGenericKEquiv e ((1 : K) ⊗ₜ[S] e ((1 : S) ⊗ₜ[R] m)) =
      (1 : K) ⊗ₜ[R] m := by
  simpa only [one_smul] using integralGenericKEquiv_tmul_integral e (1 : K) (1 : S) m

/-- Changing the fraction-field coefficient commutes with the same actual
integral comparison. The right side is the previously used native construction. -/
theorem integralGenericKEquiv_fieldChange
    (f : F ≃ₐ[S] K) (e : (S ⊗[R] M) ≃ₗ[S] N) :
    (LinearEquiv.rTensor N f.toLinearEquiv).trans
        ((integralGenericKEquiv e).restrictScalars S) =
      ((LinearEquiv.baseChange S F _ _ e.symm).restrictScalars S).trans
        ((LinearEquiv.rTensor (S ⊗[R] M) f.toLinearEquiv).trans
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K M).restrictScalars S)) :=
  LinearEquiv.toLinearMap_injective <| TensorProduct.ext rfl

end ArithCoh.Mumford.OriginalS6Divisor
