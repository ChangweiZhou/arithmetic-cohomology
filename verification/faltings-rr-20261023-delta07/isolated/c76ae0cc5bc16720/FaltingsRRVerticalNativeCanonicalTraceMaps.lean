import FaltingsRRVerticalNativeCanonicalModels

/- Exact declaration-boundary successor of native74.  -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)

local instance nativeTraceMapsClosedImmersion : IsClosedImmersion (nativeCanonicalImmersion C x v hx) :=
  originalVerticalComponent_isClosedImmersion C.toProjectiveFlatRelativeCurve x v hx

#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalTraceMaps.nativeCanonicalSourceModelMap"

abbrev nativeCanonicalSourceModelMap :=
  commonCechSourceModelMap C.toProjectiveFlatRelativeCurve
    (immersionIdealInclusion (nativeCanonicalImmersion C x v hx))
    (nativeCanonicalIdealModel C hregular hdim x v hx) (nativeCanonicalUnitModel C)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalTraceMaps.nativeCanonicalTargetModelMap"

abbrev nativeCanonicalTargetModelMap :=
  arithmeticSerreTargetModelMap C _ _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)
    (immersionIdealInclusion (nativeCanonicalImmersion C x v hx))
    (nativeCanonicalSerreIdealModel C hregular hdim x v hx)
    (nativeCanonicalSerreUnitModel C)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalTraceMaps.nativeCanonicalIdealTrace"

abbrev nativeCanonicalIdealTrace :=
  arithmeticSerreGeometricModelTrace C _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
    (nativeCanonicalIdealModel C hregular hdim x v hx)
    (nativeCanonicalSerreIdealModel C hregular hdim x v hx)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalTraceMaps.nativeCanonicalUnitTrace"

abbrev nativeCanonicalUnitTrace :=
  arithmeticSerreGeometricModelTrace C _ (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)
    (nativeCanonicalUnitModel C) (nativeCanonicalSerreUnitModel C)

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "BODY COMPLETE FaltingsRRVerticalNativeCanonicalTraceMaps"

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalSourceModelMap
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalSourceModelMap

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalTargetModelMap
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalTargetModelMap

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdealTrace
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdealTrace

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalUnitTrace
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalUnitTrace

#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeCanonicalTraceMaps"
