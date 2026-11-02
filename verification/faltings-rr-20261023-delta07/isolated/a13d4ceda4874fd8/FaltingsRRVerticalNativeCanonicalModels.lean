import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
import RequestProject.SerreLambda.ArithmeticSerreGeometricTraceNaturality
import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeLocalRankOne
import FaltingsRRActualDualBoundaryIndex
import FaltingsRRVerticalAmbientTorsion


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

#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalImmersion"

abbrev nativeCanonicalImmersion :=
  originalVerticalComponentImmersion C.toProjectiveFlatRelativeCurve x v hx
local instance : IsClosedImmersion (nativeCanonicalImmersion C x v hx) :=
  originalVerticalComponent_isClosedImmersion C.toProjectiveFlatRelativeCurve x v hx
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalIdeal"

abbrev nativeCanonicalIdeal := immersionIdealSheaf (nativeCanonicalImmersion C x v hx)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalUnit"

abbrev nativeCanonicalUnit := SheafOfModules.unit C.X.ringCatSheaf

#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalIdeal_rankOne"

include hregular hdim in
theorem nativeCanonicalIdeal_rankOne : LocallyRankOne (nativeCanonicalIdeal C x v hx) :=
  originalRegularModel_componentImmersionIdeal_locallyRankOne
    C.toProjectiveFlatRelativeCurve hregular hdim x v hx

#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalIdealModel"

def nativeCanonicalIdealModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve (nativeCanonicalIdeal C x v hx)
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalUnitModel"

def nativeCanonicalUnitModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve (nativeCanonicalUnit C)
    (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalSerreIdealModel"

def nativeCanonicalSerreIdealModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C (nativeCanonicalIdeal C x v hx)
      (nativeCanonicalIdeal_rankOne C hregular hdim x v hx))
    (arithmeticSerreTarget_locallyRankOne C _ _)
#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalModels.nativeCanonicalSerreUnitModel"

def nativeCanonicalSerreUnitModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X))
    (arithmeticSerreTarget_locallyRankOne C _ _)

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "BODY COMPLETE FaltingsRRVerticalNativeCanonicalModels"

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalImmersion
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalImmersion

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdeal
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdeal

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalUnit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalUnit

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdeal_rankOne
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdeal_rankOne

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdealModel
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalIdealModel

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalUnitModel
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalUnitModel

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalSerreIdealModel
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalSerreIdealModel

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalSerreUnitModel
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalSerreUnitModel

#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeCanonicalModels"
