import Iut.SourceFaithful.Algebra.ThetaDuplication
import GateAFiniteThetaDivisionSourceLift
import GateANativeThetaOriginalAnalyticPartial

/-! SOURCE ONLY. Bind the returned duplication theorem to the literal pinned
Tate theta and the SAME original coarse parameter. This compares the original
identity pullback with TWO coarse factors, not with an assumed single coarse
identity frame. No psi multiplication or canonical E identification is claimed. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding
open TateCurvesTheta
section Library
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem kernel_theta_library (T : TateParameter K) (u : Kˣ) :
    GateAKernels.Task1.theta (T.q : K) (u : K)=T.theta u := rfl

theorem kernel_odd_library (T : TateParameter K) (u : Kˣ) :
    GateAKernels.Task1.thetaOdd (T.q : K) (u : K)=T.thetaOdd u := by
  simp only [GateAKernels.Task1.thetaOdd,TateParameter.thetaOdd,
    ← kernel_theta_library,Units.val_neg,Units.val_pow_eq_pow_val]

theorem kernel_euler_library (T : TateParameter K) :
    GateAKernels.ThetaTriple.euler (T.q : K)=T.thetaProdFactor (-(T.q : K)) := by
  unfold GateAKernels.ThetaTriple.euler TateParameter.thetaProdFactor
  apply tprod_congr
  intro n
  rw [pow_succ]
  ring

/-- Full pinned-library duplication, multiplied so that it is valid at zero. -/
theorem pinned_duplication (T C : TateParameter K) (hQ : C.q^2=T.q) (u : Kˣ) :
    T.thetaProdFactor (-(T.q : K))*C.theta u*C.theta (-u) =
      C.thetaProdFactor (-(C.q : K))^2*T.theta (-(u^2)) := by
  have hp : (C.q : K)^2=(T.q : K) := by
    simpa only [Units.val_pow_eq_pow_val] using congrArg (fun a : Kˣ => (a : K)) hQ
  have h := GateAKernels.ThetaDuplication.theta_duplication (C.q : K) (u : K)
    C.q.ne_zero C.norm_lt_one u.ne_zero
  rw [hp] at h
  simpa only [← kernel_euler_library,← kernel_theta_library,
    Units.val_neg,Units.val_pow_eq_pow_val] using h
end Library

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open GateAFiniteThetaDivisionSourceLift GateANativeThetaOriginalAnalyticPartial
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w∈D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))

include z in
/-- Actual original raw theta retains both coarse identity/two-torsion factors,
all Euler constants and the monomial, without a chosen model/mark premise. -/
theorem original_raw_split (u : (K h27 D w)ˣ) :
    (localTate h27 D w hw).t.thetaProdFactor (-((localTate h27 D w hw).t.q : K h27 D w))*
      (divisionSourceParameter h27 D htwo w hb).theta u*
      (divisionSourceParameter h27 D htwo w hb).theta (-u)*(u : K h27 D w) =
    (divisionSourceParameter h27 D htwo w hb).thetaProdFactor
      (-((divisionSourceParameter h27 D htwo w hb).q : K h27 D w))^2 *
      rawTheta h27 D w hw u := by
  have h := pinned_duplication (localTate h27 D w hw).t
    (divisionSourceParameter h27 D htwo w hb)
    (divisionSourceParameter_square h27 D htwo w hw hb z) u
  unfold rawTheta TateParameter.thetaOdd
  linear_combination (u : K h27 D w)*h

/-- Literal original chart -j argument; it is NOT silently replaced by P_j's
unit or by an unrelated root. The chart/half-period comparison stays explicit. -/
theorem original_chart_raw_split (tau : (K h27 D w)ˣ) (j : ℕ) :
    (localTate h27 D w hw).t.thetaProdFactor (-((localTate h27 D w hw).t.q : K h27 D w))*
      (divisionSourceParameter h27 D htwo w hb).theta
        ((originalChartUnit h27 D htwo w z tau j)^D.ℓ)*
      (divisionSourceParameter h27 D htwo w hb).theta
        (-((originalChartUnit h27 D htwo w z tau j)^D.ℓ))*
      ((originalChartUnit h27 D htwo w z tau j : (K h27 D w)ˣ) : K h27 D w)^D.ℓ =
    (divisionSourceParameter h27 D htwo w hb).thetaProdFactor
      (-((divisionSourceParameter h27 D htwo w hb).q : K h27 D w))^2 *
      rawTheta h27 D w hw ((originalChartUnit h27 D htwo w z tau j)^D.ℓ) := by
  simpa only [Units.val_pow_eq_pow_val] using
    original_raw_split h27 D htwo w hw hb z ((originalChartUnit h27 D htwo w z tau j)^D.ℓ)

end Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding.kernel_theta_library
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding.kernel_odd_library
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding.kernel_euler_library
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding.pinned_duplication
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding.original_raw_split
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalDuplicationBinding.original_chart_raw_split
