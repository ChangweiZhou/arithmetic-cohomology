import GateAFiniteThetaDivisionSourceLift
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! SOURCE ONLY. The actual candidate source function field is essentially
of finite type over the ORIGINAL constants. This is one necessary input to
proving the constructed original field inclusion finite, not a substitute
for Module.Finite/Algebra.Etale over nativeR or an original model/TempObj. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaSourceFiniteType
open WeierstrassCurve Polynomial
section ActualCurve
variable {k : Type*} [Field k]

/-- The literal rank-two Weierstrass coordinate ring is finite type over k;
its generators are derived from the actual coordinate basis, not supplied. -/
theorem coordinateRing_finiteType (E : WeierstrassCurve k) :
    Algebra.FiniteType k E.toAffine.CoordinateRing := by
  letI : Module.Finite k[X] E.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis E.toAffine)
  exact Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k k[X])
    (inferInstance : Algebra.FiniteType k[X] E.toAffine.CoordinateRing)

/-- BOTH actual localizations preserve essential finite type. No nonconstant,
algebraicity, degree or finite-extension premise is added here. -/
theorem sourceFractionField_essFiniteType (E : WeierstrassCurve k)
    (d : E.toAffine.CoordinateRing) :
    Algebra.EssFiniteType k (FractionRing (Localization.Away d)) := by
  letI := coordinateRing_finiteType E
  letI : Algebra.EssFiniteType k (Localization.Away d) := inferInstance
  infer_instance
end ActualCurve

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaDivisionSourceLift
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D)
  (hb : Iut.IsBadK D (D.V.sectFin w))

/-- Instantiate that property on the SAME corrected original parameter c^ell
and ORIGINAL K, with no newly chosen field/model or per-label object. -/
theorem actualSourceFractionField_essFiniteType
    (d : WeierstrassCurve.Affine.CoordinateRing
      (Curve (divisionSourceParameter h27 D htwo w hb))) :
    Algebra.EssFiniteType (K h27 D w) (FractionRing (Localization.Away d)) :=
  sourceFractionField_essFiniteType (divisionSourceParameter h27 D htwo w hb).tateCurve d

end Iut.SourceFaithful.GateAFiniteThetaSourceFiniteType
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFiniteType.coordinateRing_finiteType
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFiniteType.sourceFractionField_essFiniteType
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFiniteType.actualSourceFractionField_essFiniteType
