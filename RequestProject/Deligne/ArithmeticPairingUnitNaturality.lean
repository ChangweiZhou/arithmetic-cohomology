import RequestProject.Deligne.ArithmeticPairingUnitTransport

/-! Naturality of the constructed ordinary unit map on the actual arithmetic
pairing. Generic dual evaluation isolates cancellation from native model data.
Full graded pairing/cube and geometric descent remain separate. -/
-- Omit only this heavy signature from optional premise-search metadata.
-- Explicit consumers and ordinary kernel/axiom checks remain available.
run_cmd Lean.modifyEnv (fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "arithmeticPairingUnitLeft_naturality")

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Deligne
private def unitEvaluation {R A B T : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup T] [Module R T] [Module.Invertible R B] [Module.Invertible R T]
    (p : A ≃ₗ[R] B) : ((A ⊗[R] Module.Dual R B) ⊗[R] (Module.Dual R T ⊗[R] T)) ≃ₗ[R] R :=
  (TensorProduct.congr
    ((TensorProduct.congr p (LinearEquiv.refl R _)).trans
      ((TensorProduct.comm R _ _).trans (Module.Invertible.linearEquiv R B)))
    (Module.Invertible.linearEquiv R T)).trans (TensorProduct.lid R R)

private def unitEvaluationChange {R A A' B B' T : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    [AddCommGroup T] [Module R T] (f : A ≃ₗ[R] A') (e : B ≃ₗ[R] B') :
    ((A ⊗[R] Module.Dual R B) ⊗[R] (Module.Dual R T ⊗[R] T)) ≃ₗ[R]
      ((A' ⊗[R] Module.Dual R B') ⊗[R] (Module.Dual R T ⊗[R] T)) :=
  TensorProduct.congr (TensorProduct.congr f e.symm.dualMap) (LinearEquiv.refl R _)

private theorem unitEvaluation_naturality {R A A' B B' T : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    [AddCommGroup T] [Module R T]
    [Module.Invertible R B] [Module.Invertible R B'] [Module.Invertible R T]
    (p : A ≃ₗ[R] B) (p' : A' ≃ₗ[R] B') (f : A ≃ₗ[R] A') (e : B ≃ₗ[R] B')
    (h : ∀ a, p' (f a) = e (p a)) :
    (unitEvaluationChange (T := T) f e).trans (unitEvaluation p') = unitEvaluation p := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext_fourfold'
  intro a b u v
  change b (e.symm (p' (f a))) * u v = b (p a) * u v
  exact congrArg (fun z : R => z * u v)
    (congrArg b ((congrArg e.symm (h a)).trans (e.symm_apply_apply (p a))))

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) {N N' : C.X.Modules}
  (hN : LocallyRankOne N) (hN' : LocallyRankOne N')

attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap

attribute [local irreducible] arithmeticPairingUnitTensorMap arithmeticPairingUnitChangeMap
  arithmeticPairingUnitLeft

theorem arithmeticPairingUnitLeft_naturality (e : N ≅ N') :
    (arithmeticPairingUnitChangeMap C hN hN' e).trans
      (arithmeticPairingUnitLeft C N' hN') = arithmeticPairingUnitLeft C N hN := by
  have h := unitEvaluation_naturality (R := 𝓞 K)
    (A := arithmeticLambdaLine C (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N)
      (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN))
    (A' := arithmeticLambdaLine C (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N')
      (sheafTensor_locallyRankOne _ N' (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN'))
    (B := arithmeticLambdaLine C N hN) (B' := arithmeticLambdaLine C N' hN')
    (T := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf)
      (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X))
    (arithmeticPairingUnitTensorMap C N hN)
    (arithmeticPairingUnitTensorMap C N' hN')
    (arithmeticLambdaIsoMap C
      (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN)
      (sheafTensor_locallyRankOne _ N' (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN')
      (sheafTensorIso (Iso.refl (SheafOfModules.unit C.X.ringCatSheaf)) e))
    (arithmeticLambdaIsoMap C hN hN' e)
    (arithmeticPairingUnitTensorMap_natural_apply C hN hN' e)
  unfold arithmeticPairingUnitChangeMap arithmeticPairingUnitLeft
  exact h

end ArithCoh.Deligne
