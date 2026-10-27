import GateAFiniteThetaOriginalModelMap
import GateAFiniteThetaDivisionSourceLift

/-! SOURCE ONLY: combine accepted corrected division-coordinate source with
accepted ORIGINAL model change. This is the Q-coordinate algebra map, not the
auxiliary fixed-base u^(2ell) map. Injectivity, native invariant field and actual
formal source/model/Galois/marked tempered fibre comparisons remain separate. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalDivisionModelMap
open NumberField Iut.LocalConstruct TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints GateANativeThetaOriginalMarkedCoordinate
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaOriginalPowerMap
open GateAFiniteThetaOriginalModelMap GateAFiniteThetaDivisionSourceLift GateATateModel
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

include hw z tau htau in
/-- The literal original Q-coordinate source/algebra map, with no arbitrary
model-equivalence, scalar witness or division-coordinate marking premise. -/
theorem exists_originalDivisionModelMap (j : ℕ) :
    ∃ A0 B0 d : WeierstrassCurve.Affine.CoordinateRing
        (Curve (divisionSourceParameter h27 D htwo w hb)), d ≠ 0 ∧
      ∃ g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] Localization.Away d,
        g (GateAKernels.TateFraction.xGen (localCurve h27 D w).E) =
          GateAKernels.TateFraction.xFrac (divisionSourceParameter h27 D htwo w hb).tateCurve A0 d ∧
        g (GateAKernels.TateFraction.yGen (localCurve h27 D w).E) =
          GateAKernels.TateFraction.yFrac (divisionSourceParameter h27 D htwo w hb).tateCurve B0 d := by
  exact exists_modelChangedPowerMap (localTate h27 D w hw).t
    (divisionSourceParameter h27 D htwo w hb) 1 (by decide)
    (by simpa only [Nat.mul_one] using divisionSourceParameter_square h27 D htwo w hw hb z)
    (by norm_num) (divisionWitness h27 D htwo w hw hb z tau htau j)
    (power_offOrbit (localTate h27 D w hw).t 1 _
      (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j))
    (localCurve h27 D w).E (modelChange h27 D w hw) (modelChange_smul h27 D w hw)

end Iut.SourceFaithful.GateAFiniteThetaOriginalDivisionModelMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalDivisionModelMap.exists_originalDivisionModelMap
