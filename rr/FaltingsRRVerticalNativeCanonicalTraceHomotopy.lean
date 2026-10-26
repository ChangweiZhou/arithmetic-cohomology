import FaltingsRRVerticalNativeCanonicalTraceMaps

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

local instance nativeTraceHomotopyClosedImmersion : IsClosedImmersion (nativeCanonicalImmersion C x v hx) :=
  originalVerticalComponent_isClosedImmersion C.toProjectiveFlatRelativeCurve x v hx

#eval IO.eprintln "BEGIN FaltingsRRVerticalNativeCanonicalTraceHomotopy.nativeCanonicalTraceHomotopy"

/-- EXACT accepted S3B/common-resolution homotopy on the native two arrows. -/
def nativeCanonicalTraceHomotopy : TwoTermHomotopy
    ((nativeCanonicalIdealTrace C hregular hdim x v hx).comp
      (nativeCanonicalTargetModelMap C hregular hdim x v hx))
    ((dualHom (nativeCanonicalSourceModelMap C hregular hdim x v hx)).comp
      (nativeCanonicalUnitTrace C)) :=
  (arithmeticSerreGeometricModelTrace_naturality C _ _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)
    (immersionIdealInclusion (nativeCanonicalImmersion C x v hx))
    (nativeCanonicalIdealModel C hregular hdim x v hx) (nativeCanonicalUnitModel C)
    (nativeCanonicalSerreIdealModel C hregular hdim x v hx)
    (nativeCanonicalSerreUnitModel C)).some

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "BODY COMPLETE FaltingsRRVerticalNativeCanonicalTraceHomotopy"

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalTraceHomotopy
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalTraceHomotopy

#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeCanonicalTraceHomotopy"
