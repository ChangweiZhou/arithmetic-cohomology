import GateAFiniteThetaOriginalCoordinateAssembly
import EllipticCurves.FunctionField.CoordinateRingNormalGeneral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! SOURCE ONLY. Normality is inherited from the pinned original elliptic
coordinate-ring theorem through the two EXACT localizations. No source-open
finiteness, integrality over nativeR, or model equivalence is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaSourceOpenNormal
open WeierstrassCurve GateAFiniteThetaNativeSourceOpen
universe u
variable {k : Type u} [Field k]

theorem sourceAway_integrallyClosed (C : WeierstrassCurve k) [C.IsElliptic]
    (d : C.toAffine.CoordinateRing) (hd : d ≠ 0) :
    IsIntegrallyClosed (Localization.Away d) :=
  isIntegrallyClosed_of_isLocalization (Localization.Away d) (Submonoid.powers d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)

theorem sourcePsi_integrallyClosed [CharZero k]
    (C : WeierstrassCurve k) [C.IsElliptic] (d : C.toAffine.CoordinateRing) (hd : d ≠ 0)
    (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)
    (g : E.toAffine.CoordinateRing →ₐ[k] Localization.Away d) (hg : Function.Injective g) :
    IsIntegrallyClosed (SourcePuncturedRing E n g) := by
  letI : IsDomain (Localization.Away d) := IsLocalization.Away.isDomain _ hd
  letI : IsIntegrallyClosed (Localization.Away d) := sourceAway_integrallyClosed C d hd
  exact isIntegrallyClosed_of_isLocalization (SourcePuncturedRing E n g)
    (Submonoid.powers (g (ActualOriginalThetaDivisionChartIso.sElem E n)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (originalPuncture_ne_zero E n g hg))

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualOriginalThetaQEvaluationPoints GateAFiniteThetaDivisionSourceLift
open GateAFiniteThetaOriginalCoordinateAssembly
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w)) (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- Normality of the SAME actual commonzero source open, not a replacement ring. -/
theorem actualSourcePsi_integrallyClosed :
    let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
    IsIntegrallyClosed (SourcePuncturedRing (localCurve h27 D w).E
      (localCurve h27 D w).level W.coordinateMap) := by
  let C := divisionSourceParameter h27 D htwo w hb
  letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
  let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
  exact sourcePsi_integrallyClosed C.tateCurve W.denominator W.denominator_ne_zero
    (localCurve h27 D w).E (localCurve h27 D w).level W.coordinateMap W.coordinateMap_injective

end Iut.SourceFaithful.GateAFiniteThetaSourceOpenNormal
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenNormal.sourceAway_integrallyClosed
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenNormal.sourcePsi_integrallyClosed
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceOpenNormal.actualSourcePsi_integrallyClosed
