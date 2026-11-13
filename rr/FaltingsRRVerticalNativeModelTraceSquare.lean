import RequestProject.SerreLambda.ArithmeticSerreGeometricTraceNaturality
import RequestProject.Faltings.Calculus.OriginalVerticalComponentNativeLocalRankOne
import FaltingsRRActualDualBoundaryIndex
import FaltingsRRVerticalAmbientTorsion

/- SOURCE ONLY / UNCOMPILED.
The accepted geometric trace naturality theorem is applied DIRECTLY to the
native ideal inclusion I_V -> O_X. Both finite-model arrows are its original
source-map and contravariant geometric target-map lifts. These equations are
not obtained by choosing cohomology isomorphisms and declaring a square.
-/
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

abbrev nativeCanonicalImmersion :=
  originalVerticalComponentImmersion C.toProjectiveFlatRelativeCurve x v hx
local instance : IsClosedImmersion (nativeCanonicalImmersion C x v hx) :=
  originalVerticalComponent_isClosedImmersion C.toProjectiveFlatRelativeCurve x v hx
abbrev nativeCanonicalIdeal := immersionIdealSheaf (nativeCanonicalImmersion C x v hx)
abbrev nativeCanonicalUnit := SheafOfModules.unit C.X.ringCatSheaf

theorem nativeCanonicalIdeal_rankOne : LocallyRankOne (nativeCanonicalIdeal C x v hx) :=
  originalRegularModel_componentImmersionIdeal_locallyRankOne
    C.toProjectiveFlatRelativeCurve hregular hdim x v hx

def nativeCanonicalIdealModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve (nativeCanonicalIdeal C x v hx)
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
def nativeCanonicalUnitModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve (nativeCanonicalUnit C)
    (locallyRankOne_unit C.X)
def nativeCanonicalSerreIdealModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C (nativeCanonicalIdeal C x v hx)
      (nativeCanonicalIdeal_rankOne C hregular hdim x v hx))
    (arithmeticSerreTarget_locallyRankOne C _ _)
def nativeCanonicalSerreUnitModel :=
  commonCechFiniteModel C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTarget C (nativeCanonicalUnit C) (locallyRankOne_unit C.X))
    (arithmeticSerreTarget_locallyRankOne C _ _)

abbrev nativeCanonicalSourceModelMap :=
  commonCechSourceModelMap C.toProjectiveFlatRelativeCurve
    (immersionIdealInclusion (nativeCanonicalImmersion C x v hx))
    (nativeCanonicalIdealModel C hregular hdim x v hx) (nativeCanonicalUnitModel C)
abbrev nativeCanonicalTargetModelMap :=
  arithmeticSerreTargetModelMap C _ _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx) (locallyRankOne_unit C.X)
    (immersionIdealInclusion (nativeCanonicalImmersion C x v hx))
    (nativeCanonicalSerreIdealModel C hregular hdim x v hx)
    (nativeCanonicalSerreUnitModel C)
abbrev nativeCanonicalIdealTrace :=
  arithmeticSerreGeometricModelTrace C _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
    (nativeCanonicalIdealModel C hregular hdim x v hx)
    (nativeCanonicalSerreIdealModel C hregular hdim x v hx)
abbrev nativeCanonicalUnitTrace :=
  arithmeticSerreGeometricModelTrace C _ (locallyRankOne_unit C.X)
    (nativeCanonicalUnitModel C) (nativeCanonicalSerreUnitModel C)

/-- EXACT accepted S3B/common-resolution homotopy on the native two arrows. -/
def nativeCanonicalTraceHomotopy : TwoTermHomotopy
    ((nativeCanonicalIdealTrace C hregular hdim x v hx).comp
      (nativeCanonicalTargetModelMap C hregular hdim x v hx))
    ((dualHom (nativeCanonicalSourceModelMap C hregular hdim x v hx)).comp
      (nativeCanonicalUnitTrace C)) :=
  (arithmeticSerreGeometricModelTrace_naturality C _ _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx) (locallyRankOne_unit C.X)
    (immersionIdealInclusion (nativeCanonicalImmersion C x v hx))
    (nativeCanonicalIdealModel C hregular hdim x v hx) (nativeCanonicalUnitModel C)
    (nativeCanonicalSerreIdealModel C hregular hdim x v hx)
    (nativeCanonicalSerreUnitModel C)).some

theorem nativeCanonicalTraceSquare_H0 :
    (nativeCanonicalIdealTrace C hregular hdim x v hx).H0map.comp
        (nativeCanonicalTargetModelMap C hregular hdim x v hx).H0map =
      (dualHom (nativeCanonicalSourceModelMap C hregular hdim x v hx)).H0map.comp
        (nativeCanonicalUnitTrace C).H0map := by
  simpa only [TwoTermHom.H0map_comp] using
    H0map_eq_of_homotopy (nativeCanonicalTraceHomotopy C hregular hdim x v hx)

theorem nativeCanonicalTraceSquare_H1 :
    (nativeCanonicalIdealTrace C hregular hdim x v hx).H1map.comp
        (nativeCanonicalTargetModelMap C hregular hdim x v hx).H1map =
      (dualHom (nativeCanonicalSourceModelMap C hregular hdim x v hx)).H1map.comp
        (nativeCanonicalUnitTrace C).H1map := by
  simpa only [TwoTermHom.H1map_comp] using
    H1map_eq_of_homotopy (nativeCanonicalTraceHomotopy C hregular hdim x v hx)

end ArithCoh.Faltings.RiemannRochConstruction
