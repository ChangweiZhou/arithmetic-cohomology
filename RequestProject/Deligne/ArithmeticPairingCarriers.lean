import RequestProject.SerreLambda.ArithmeticSerreCanonical
import RequestProject.DRR.Divisor.CurveInsertionPairing
import RequestProject.DRR.Divisor.TwistTensor

/-! Original arithmetic-surface determinant pairing carriers for Deligne6/7.2.
The unit and tensor product are LITERALLY the actual structure sheaf and
sheafTensor on the original curve. The native arithmetic S6 lambda objects
are reused, not replaced by four independent CBun inputs or Picard classes.
The negative-Cartier map uses the actual multiplication sheaf isomorphism
and existing nonacyclic insertion map. Intrinsic full pairing coherence,
actual derived-object interpretation, embedding/base-change and Mumford
normalization remain separate. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- Actual native determinant carrier with actual unit/tensor factors.
No independently supplied O or LM object occurs in this interface. -/
abbrev arithmeticPairingLine (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  CrossEffectLine (𝓞 K)
    (arithmeticLambdaLine C (sheafTensor L M) (sheafTensor_locallyRankOne L M hL hM))
    (arithmeticLambdaLine C M hM) (arithmeticLambdaLine C L hL)
    (arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))

/-- Construct the source comparison from the actual multiplication-induced
O(-E) tensor N ≅ N(-E) sheaf map, through its actual determinant transport. -/
def arithmeticNegativePairingToInsertion (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN ≃ₗ[𝓞 K]
      arithmeticNegativeInsertionCrossEffectLine C E N hN :=
  TensorProduct.congr
    (TensorProduct.congr
      (arithmeticLambdaIsoMap C
        (sheafTensor_locallyRankOne _ N (locallyRankOne_twistDownUnit E) hN)
        (locallyRankOne_twistDown E.ι N E.cartier hN) (twistDownTensorIso E.ι N hN))
      (LinearEquiv.refl (𝓞 K) _))
    (LinearEquiv.refl (𝓞 K) _)

/-- Genuine original negative-Cartier norm comparison, retaining full integral
H1 and the exact pre-existing insertion signs. No final pairing/Mumford map,
class equality, metric or scalar comparison is a premise. -/
def arithmeticPairingNegativeDivisor (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K)
        ↥((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N
          (hN := hN)).lattice : Submodule (𝓞 K) K) ⊗[𝓞 K]
        (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
          (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice) :=
  (arithmeticNegativePairingToInsertion C E N hN).trans
    (arithmeticNegativeInsertionCrossEffect C E N hN)

end ArithCoh.Deligne
