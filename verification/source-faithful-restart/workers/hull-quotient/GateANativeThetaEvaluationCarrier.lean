import GateANativeThetaEvaluation
import GateAFiniteThetaCoordinateEvaluation

/-!
The ORIGINAL marked doubled points lie off the actual finite carrier's period
orbit. The carrier half-period power is retained explicitly. This discharges
an actual marking input to coordinate-ring/theta evaluation, rather than
assuming that the marked point lies in the required open set.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateANativeThetaEvaluationCarrier
open NumberField Iut.Anabelian ActualHolomorphicPrimeStrip
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationAnalytic GateANativeThetaEvaluation
open GateAFiniteThetaCoordinateEvaluation
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))

include hw hb in
/-- Every original marked point, including the common zero, avoids the actual
carrier lattice. Here M=Nk for the source-compatible finite carrier. -/
theorem original_mark_offOrbit (M : ℕ+)
    (C : TateCurvesTheta.TateParameter (K h27 D w))
    (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)
    (hC : C.q = (z.val ^ D.ℓ) ^ (M : ℕ)) (j : ℕ) (n : ℤ) :
    (C.q : K h27 D w)^n * (doubleUnit h27 D htwo w z tau j : K h27 D w) ≠ 1 := by
  intro he
  let U := doubleUnit h27 D htwo w z tau j
  have heU : C.q^n * U = 1 := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_one] using he
  have hu : U = C.q^(-n) := by
    apply mul_left_cancel (a := C.q^n)
    rw [heU, ← zpow_add, add_neg_cancel, zpow_zero]
  have hCsq : C.q^2 = (levelTate h27 D w hw M).q := by
    rw [hC]
    change ((z.val ^ D.ℓ) ^ (M : ℕ))^2 = (localTate h27 D w hw).t.q ^ (M : ℕ)
    rw [← pow_mul, Nat.mul_comm (M : ℕ) 2, pow_mul,
      originalHalfPeriod_square h27 D htwo w hw hb z]
  have hs : U^2 = (levelTate h27 D w hw M).q ^ (-n) := by
    rw [hu, ← zpow_natCast (C.q^(-n)) 2, ← zpow_mul]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm (-n) (2 : ℤ), zpow_mul]
    change (C.q ^ (2 : ℕ)) ^ (-n) = (levelTate h27 D w hw M).q ^ (-n)
    rw [hCsq]
  apply levelTheta_doubleUnit_ne_zero h27 D htwo w hw hb M z tau htau j
  apply ((levelTate h27 D w hw M).thetaOdd_eq_zero_iff U).mpr
  refine ⟨-n, ?_⟩
  simpa only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val] using
    congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) hs

include hw hb in
/-- Package the SAME original doubleUnit as a point of the consumer's actual open. -/
def originalMarkedCarrier (M : ℕ+)
    (C : TateCurvesTheta.TateParameter (K h27 D w))
    (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)
    (hC : C.q = (z.val ^ D.ℓ) ^ (M : ℕ)) (j : ℕ) : OffOrbit C :=
  ⟨doubleUnit h27 D htwo w z tau j,
    original_mark_offOrbit h27 D htwo w hw hb M C z tau htau hC j⟩

end Iut.SourceFaithful.GateANativeThetaEvaluationCarrier
#print axioms Iut.SourceFaithful.GateANativeThetaEvaluationCarrier.original_mark_offOrbit
#print axioms Iut.SourceFaithful.GateANativeThetaEvaluationCarrier.originalMarkedCarrier
