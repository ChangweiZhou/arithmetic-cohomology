import GateAFiniteThetaSourcePunctures
import GateANativeThetaOriginalMarkedCoordinate
import GateANativeThetaEvaluation

/-! SOURCE ONLY. Original fixed2ell source Tate parameter and original point
cusp complement, with no new scalar root and no marked tempered fibre claim. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalSourceParameter
open NumberField Iut.LocalConstruct TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open GateANativeThetaOriginalMarkedCoordinate GateANativeThetaEvaluation
open GateAFiniteThetaSourcePunctures ActualNativeTateBase
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))

/-- SAME retained source root, not the arbitrary marking z or its half period. -/
def sourceParameter : TateParameter (K h27 D w) where
  q := qrootUnit D htwo (D.V.sectFin w)
  norm_lt_one := qroot_norm_lt_one D (D.V.sectFin w) htwo hb

/-- Actual fixed source2ell → original Tate parameter relation. -/
theorem sourceParameter_power (z : rootFiber D htwo (D.V.sectFin w)) :
    (sourceParameter h27 D htwo w hb).q^(2*D.ℓ) = (localTate h27 D w hw).t.q :=
  z.property.symm.trans (original_root_power h27 D htwo w hw hb z)

include hb in
/-- The actual scalar marked lift lies in the original cusp preimage complement.
No all-N root system/model or markedPath comparison is supplied. -/
theorem originalMarked_not_cusp (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    ¬ sourceCusp (localTate h27 D w hw).t D.ℓ
      (fixedEllCoordinate h27 D htwo w z tau j) := by
  intro hcusp
  have hz := (thetaPower_zero_iff (localTate h27 D w hw).t D.ℓ
    (fixedEllCoordinate h27 D htwo w z tau j)).mpr hcusp
  rw [fixedEllCoordinate_ell h27 D htwo w z tau htau j] at hz
  have hn := levelTheta_doubleUnit_ne_zero h27 D htwo w hw hb (1 : ℕ+) z tau htau j
  have hn' : (localTate h27 D w hw).t.thetaOdd
      (doubleUnit h27 D htwo w z tau j) ≠ 0 := by
    simpa [levelTate] using hn
  exact hn' hz

end Iut.SourceFaithful.GateAFiniteThetaOriginalSourceParameter
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalSourceParameter.sourceParameter
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalSourceParameter.sourceParameter_power
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalSourceParameter.originalMarked_not_cusp
