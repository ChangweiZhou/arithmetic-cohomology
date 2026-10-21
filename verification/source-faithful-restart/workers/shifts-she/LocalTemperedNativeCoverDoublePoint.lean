import LocalTemperedNativeCoverPoint
import LocalSourceBindingNativeDoubleCover

/-!
# The literal rational branch of the original doubled cover

The marked normalization residue is constructed at tau^ell*z^j on the
unchanged original elliptic curve. The actual doubled-cover puncture
condition is discharged by the checked original Tate calculation.
No rational residue, section, or subgroup membership is assumed.

Draft pending its own scoped check.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable

namespace Iut.SourceFaithful.LocalTemperedNativeCoverDoublePoint

open NumberField Iut.Anabelian Iut.Anabelian.Genuine
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingNativeDoubleCover LocalTemperedNativeCoverPoint

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w))

/-- The effective level is the actual positive doubled prime level. -/
theorem doubled_effLevel :
    effLevel (doubledCurve h27 D htwo w hw z).level =
      (doubledCurve h27 D htwo w hw z).level := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  have hpos : (doubledCurve h27 D htwo w hw z).level ≠ 0 := by
    change 2 * (localCurve h27 D w).level ≠ 0
    rw [ActualOriginalThetaQEvaluationPoints.local_level h27 D w hw]
    omega
  exact if_neg hpos

/-- The literal doubled branch avoids the actual division-chart denominator. -/
theorem branch_effLevel_ne_zero (tau : (K h27 D w)ˣ)
    (htau : tau^2 = -1) (j : ℕ) :
    effLevel (doubledCurve h27 D htwo w hw z).level •
      branchPoint h27 D htwo w hw z tau j ≠ 0 := by
  rw [doubled_effLevel]
  intro hz
  exact branchPoint_not_puncture h27 D htwo w hw
    (D.V.isBadPlace_sectFin hw) z tau htau j
    (AddSubgroup.torsionBy.nsmul_iff.mpr hz)

/-- The exact original native normalization evaluated at the literal branch;
this is built through the marked division chart and its actual ring inclusion. -/
def doubledEvaluation (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    (galoisData (localCurve h27 D w).E
      (doubledCurve h27 D htwo w hw z).level
      (doubledCurve h27 D htwo w hw z).M false).R →ₐ[K h27 D w] K h27 D w :=
  nativePointEvaluation (localCurve h27 D w).E
    (doubledCurve h27 D htwo w hw z).level
    (doubledCurve h27 D htwo w hw z).M
    (branchPoint h27 D htwo w hw z tau j)
    (branch_effLevel_ne_zero h27 D htwo w hw z tau htau j)

theorem doubledEvaluation_base (tau : (K h27 D w)ˣ)
    (htau : tau^2 = -1) (j : ℕ) (a : K h27 D w) :
    doubledEvaluation h27 D htwo w hw z tau htau j
        (algebraMap (K h27 D w) _ a) = a :=
  (doubledEvaluation h27 D htwo w hw z tau htau j).commutes a

end Iut.SourceFaithful.LocalTemperedNativeCoverDoublePoint

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoublePoint.doubled_effLevel
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoublePoint.branch_effLevel_ne_zero
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoublePoint.doubledEvaluation_base
