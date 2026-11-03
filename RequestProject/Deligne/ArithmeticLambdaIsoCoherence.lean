import RequestProject.Deligne.ArithmeticPairingCarriers

/-! Identity, composition and inverse for the actual original-sheaf determinant
transport used by Deligne's pairing carriers. These are equalities of the SAME
chosen common-Cech determinant maps, proved from actual coefficient-map
composition and homotopy-invariant determinant transport. They assert no
scheme base-change, pairing biadditivity or Mumford normalization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {L M N : C.X.Modules}
  (hL : LocallyRankOne L) (hM : LocallyRankOne M) (hN : LocallyRankOne N)

attribute [local irreducible] integralDeterminantData commonCechFiniteModel

theorem arithmeticLambdaIsoMap_refl :
    arithmeticLambdaIsoMap C hL hL (Iso.refl L) = LinearEquiv.refl (𝓞 K) _ := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let a0 := integralDeterminantData (𝓞 K) K P.P0
  let a1 := integralDeterminantData (𝓞 K) K P.P1
  change modelDeterminantAlong P P a0 a1 a0 a1
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve (𝟙 L))
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve (Iso.refl L)) =
      LinearEquiv.refl (𝓞 K) _
  have hid := commonCechTruncationMap_id C.toProjectiveFlatRelativeCurve (L := L)
  simpa only [hid] using modelDeterminantAlong_id P a0 a1

theorem arithmeticLambdaIsoMap_trans (e : L ≅ M) (f : M ≅ N) :
    (arithmeticLambdaIsoMap C hL hM e).trans (arithmeticLambdaIsoMap C hM hN f) =
      arithmeticLambdaIsoMap C hL hN (e.trans f) := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := commonCechFiniteModel C.toProjectiveFlatRelativeCurve M hM
  let T := commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN
  let a0 := integralDeterminantData (𝓞 K) K P.P0
  let a1 := integralDeterminantData (𝓞 K) K P.P1
  let b0 := integralDeterminantData (𝓞 K) K Q.P0
  let b1 := integralDeterminantData (𝓞 K) K Q.P1
  let c0 := integralDeterminantData (𝓞 K) K T.P0
  let c1 := integralDeterminantData (𝓞 K) K T.P1
  let u := commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom
  let v := commonCechTruncationMap C.toProjectiveFlatRelativeCurve f.hom
  have hu := commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e
  have hv := commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve f
  change (modelDeterminantAlong P Q a0 a1 b0 b1 u hu).trans
      (modelDeterminantAlong Q T b0 b1 c0 c1 v hv) =
    modelDeterminantAlong P T a0 a1 c0 c1
      (commonCechTruncationMap C.toProjectiveFlatRelativeCurve (e.trans f).hom)
      (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve (e.trans f))
  have hcomp : commonCechTruncationMap C.toProjectiveFlatRelativeCurve (e.trans f).hom =
      v.comp u := commonCechTruncationMap_comp C.toProjectiveFlatRelativeCurve e.hom f.hom
  simpa only [hcomp] using
    modelDeterminantAlong_comp P Q T a0 a1 b0 b1 c0 c1 u v hu hv

theorem arithmeticLambdaIsoMap_inverse (e : L ≅ M) :
    (arithmeticLambdaIsoMap C hL hM e).trans
      (arithmeticLambdaIsoMap C hM hL e.symm) = LinearEquiv.refl (𝓞 K) _ := by
  calc
    _ = arithmeticLambdaIsoMap C hL hL (e.trans e.symm) :=
      arithmeticLambdaIsoMap_trans C hL hM hL e e.symm
    _ = arithmeticLambdaIsoMap C hL hL (Iso.refl L) :=
      congrArg (fun i : L ≅ L => arithmeticLambdaIsoMap C hL hL i) (by simp)
    _ = LinearEquiv.refl (𝓞 K) _ := arithmeticLambdaIsoMap_refl C hL

end ArithCoh.Deligne
