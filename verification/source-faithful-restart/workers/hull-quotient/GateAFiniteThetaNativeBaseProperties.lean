import ActualOriginalThetaResidueLocal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! SOURCE ONLY. Ring properties transported from the literal original native
invariant-field coordinate ring. No alternate affine model is supplied. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties
open Iut.Anabelian.Genuine NumberField Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaResidueLocal
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

/-- The fraction-field algebra uses the SAME native coordinate equivalence. -/
abbrev nativeFractionAlgebra : Algebra ((nativeAffine h27 D w).R) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M) := by
  letI : Algebra (NativeCoordinateRing h27 D w) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M) :=
    inferInstanceAs (Algebra (AffOrbicurve.coordRing (K h27 D w) (xG (localCurve h27 D w).E) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M))
  exact ((algebraMap (NativeCoordinateRing h27 D w) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)).comp
    (nativeCoordinateEquiv h27 D w).toRingHom).toAlgebra

theorem nativeBase_isDomain : IsDomain ((nativeAffine h27 D w).R) :=
  (nativeCoordinateEquiv h27 D w).toRingEquiv.toMulEquiv.isDomain_iff.mpr inferInstance

private theorem coordinateDedekind : IsDedekindDomain (NativeCoordinateRing h27 D w) :=
  AffOrbicurve.isDedekindDomain_ring (xG (localCurve h27 D w).E)
    (transcendental_xG (localCurve h27 D w).E) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)

theorem nativeBase_isIntegrallyClosed : IsIntegrallyClosed ((nativeAffine h27 D w).R) := by
  letI := coordinateDedekind h27 D w
  exact IsIntegrallyClosed.of_equiv (nativeCoordinateEquiv h27 D w).symm.toRingEquiv

theorem nativeBase_isNoetherianRing : IsNoetherianRing ((nativeAffine h27 D w).R) := by
  letI := coordinateDedekind h27 D w
  exact isNoetherianRing_of_ringEquiv (NativeCoordinateRing h27 D w) (nativeCoordinateEquiv h27 D w).symm.toRingEquiv

theorem nativeBase_isFractionRing :
    letI := nativeFractionAlgebra h27 D w
    IsFractionRing ((nativeAffine h27 D w).R) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M) := by
  letI : Algebra (NativeCoordinateRing h27 D w) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M) :=
    inferInstanceAs (Algebra (AffOrbicurve.coordRing (K h27 D w) (xG (localCurve h27 D w).E) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M))
  letI := AffOrbicurve.isFractionRing_coordRing (xG (localCurve h27 D w).E) (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
    (S := (geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M)) (nativeCoordinateEquiv h27 D w).symm.toRingEquiv).mp inferInstance

end Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties.nativeFractionAlgebra
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties.nativeBase_isDomain
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties.nativeBase_isIntegrallyClosed
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties.nativeBase_isNoetherianRing
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeBaseProperties.nativeBase_isFractionRing
