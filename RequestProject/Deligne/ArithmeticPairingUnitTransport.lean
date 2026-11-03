import RequestProject.Deligne.ArithmeticPairingUnit
import RequestProject.Deligne.ArithmeticTensorUnitNaturality

/-! The actual coefficient-induced tensor-unit transport square on the ACTUAL arithmetic
pairing carriers. The sheaf square is proved from sheafification; lambda
composition is the actual coefficient-induced determinant composition.
Graded pairing normalization and cover/base-change remain separate. -/
/-! Lean4.28's optional premise-search export traverses these two large native
carrier signatures after local opacity has ended. Omit only their names from
that search index via Lean's documented API. The declarations, kernel checks
and ordinary recursive axiom reports are unchanged. -/
run_cmd Lean.modifyEnv (fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry (Lean.LibrarySuggestions.nameDenyListExt.addEntry env "arithmeticPairingUnitTensorMap_naturality") "arithmeticPairingUnitTensorMap_natural_apply")

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Deligne

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) {N N' : C.X.Modules}
  (hN : LocallyRankOne N) (hN' : LocallyRankOne N')

attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap

theorem arithmeticPairingUnitTensorMap_naturality (e : N ≅ N') :
    (arithmeticLambdaIsoMap C
      (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN)
      (sheafTensor_locallyRankOne _ N' (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN')
      (sheafTensorIso (Iso.refl (SheafOfModules.unit C.X.ringCatSheaf)) e)).trans
        (arithmeticPairingUnitTensorMap C N' hN') =
      (arithmeticPairingUnitTensorMap C N hN).trans (arithmeticLambdaIsoMap C hN hN' e) := by
  have hleft := arithmeticLambdaIsoMap_trans C
    (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN)
    (sheafTensor_locallyRankOne _ N' (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN') hN'
    (sheafTensorIso (Iso.refl (SheafOfModules.unit C.X.ringCatSheaf)) e)
    (sheafTensorLeftUnitIso N')
  have hright := arithmeticLambdaIsoMap_trans C
    (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN) hN hN'
    (sheafTensorLeftUnitIso N) e
  exact hleft.trans ((congrArg
    (fun i : sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N ≅ N' =>
      arithmeticLambdaIsoMap C
        (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN) hN' i)
    (arithmeticTensorLeftUnit_iso_naturality C.toProjectiveFlatRelativeCurve e)).trans hright.symm)

theorem arithmeticPairingUnitTensorMap_natural_apply (e : N ≅ N')
    (a : arithmeticLambdaLine C
      (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N)
      (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN)) :
    arithmeticPairingUnitTensorMap C N' hN'
      (arithmeticLambdaIsoMap C
        (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN)
        (sheafTensor_locallyRankOne _ N' (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN')
        (sheafTensorIso (Iso.refl (SheafOfModules.unit C.X.ringCatSheaf)) e) a) =
      arithmeticLambdaIsoMap C hN hN' e (arithmeticPairingUnitTensorMap C N hN a) := by
  exact congrArg (fun f : _ ≃ₗ[𝓞 K] _ => f a)
    (arithmeticPairingUnitTensorMap_naturality C hN hN' e)

/-- The actual isomorphism transports both tensor and inverse lambda factors. -/
def arithmeticPairingUnitChangeMap (e : N ≅ N') :
    arithmeticPairingLine C (SheafOfModules.unit C.X.ringCatSheaf) N
      (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN ≃ₗ[𝓞 K]
    arithmeticPairingLine C (SheafOfModules.unit C.X.ringCatSheaf) N'
      (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN' :=
  TensorProduct.congr
    (TensorProduct.congr
      (arithmeticLambdaIsoMap C
        (sheafTensor_locallyRankOne _ N (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN)
        (sheafTensor_locallyRankOne _ N' (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) hN')
        (sheafTensorIso (Iso.refl (SheafOfModules.unit C.X.ringCatSheaf)) e))
      (arithmeticLambdaIsoMap C hN hN' e).symm.dualMap)
    (LinearEquiv.refl (𝓞 K) _)


end ArithCoh.Deligne
