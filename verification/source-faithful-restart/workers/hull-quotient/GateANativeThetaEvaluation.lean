import ActualOriginalThetaQEvaluationAnalytic
import Iut.SourceFaithful.Algebra.ThetaLibraryBridge

/-!
Literal evaluation of the original relative odd-theta germ, retaining its common zero
normalizer. These are local analytic identities, not an identification of the original
source cover class with this germ. The latter comparison is still required for hJoint.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaEvaluation
open NumberField Iut.Anabelian ActualHolomorphicPrimeStrip
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationAnalytic

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))

include hb in
/-- Exact analytic value, before taking any ell-th root or forgetting its sign. -/
theorem normalizedTheta_doubleUnit (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    normalizedTheta h27 D w hw tau (doubleUnit h27 D htwo w z tau j) =
      (z.val : K h27 D w) ^ (-((D.ℓ : ℤ) * (j : ℤ)^2)) := by
  rw [normalizedTheta, rawTheta_period h27 D htwo w hw hb z tau htau j,
    mul_div_cancel_right₀ _ (rawTheta_tau_ne_zero h27 D w hw tau htau)]

/-- The finite-level analytic parameter is the original q raised to N, not its
half-period; no new field or independent root is introduced. -/
def levelTate (N : ℕ+) : TateCurvesTheta.TateParameter (K h27 D w) where
  q := (localTate h27 D w hw).t.q ^ (N : ℕ)
  norm_lt_one := by
    simpa only [Units.val_pow_eq_pow_val, norm_pow] using
      pow_lt_one₀ (norm_nonneg ((localTate h27 D w hw).t.q : K h27 D w))
        (localTate h27 D w hw).t.norm_lt_one N.ne_zero

include hb in
/-- The source half-period is exactly z^ell, and its square is original q. -/
theorem originalHalfPeriod_square (z : rootFiber D htwo (D.V.sectFin w)) :
    (z.val ^ D.ℓ)^2 = (localTate h27 D w hw).t.q := by
  rw [← pow_mul, show D.ℓ*2=2*D.ℓ by omega]
  exact original_root_power h27 D htwo w hw hb z

include hb in
/-- Identify the finite-level scalar quotient with its existing algebraic
formula, retaining the original half-period and actual q^N denominator. -/
theorem levelQuotient_eq_F (N : ℕ+) (z : rootFiber D htwo (D.V.sectFin w))
    (u : (K h27 D w)ˣ) :
    Algebra.ThetaAutomorphy.F (z.val ^ D.ℓ) (N : ℕ) u =
      rawTheta h27 D w hw u / (levelTate h27 D w hw N).thetaOdd u ^ (N : ℕ) := by
  apply Algebra.ThetaLibraryBridge.F_eq_library
  · exact originalHalfPeriod_square h27 D htwo w hw hb z
  · change ((z.val ^ D.ℓ) ^ (N : ℕ))^2 = (localTate h27 D w hw).t.q ^ (N : ℕ)
    rw [← pow_mul, Nat.mul_comm (N : ℕ) 2, pow_mul,
      originalHalfPeriod_square h27 D htwo w hw hb z]

include hb in
/-- Genuine nonvanishing of every finite-level denominator at every original
marked doubled point, including the common zero label. The proof uses the
actual zero divisor criterion, not totalized division or a periodicity identity. -/
theorem levelTheta_doubleUnit_ne_zero (N : ℕ+)
    (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    (levelTate h27 D w hw N).thetaOdd (doubleUnit h27 D htwo w z tau j) ≠ 0 := by
  let T := (localTate h27 D w hw).t
  let U := doubleUnit h27 D htwo w z tau j
  have hp : -(U ^ 2) = T.q ^ (j : ℤ) := by
    dsimp [U]
    rw [doubleUnit_square h27 D htwo w z tau htau, evaluationUnit,
      (ell_odd h27 D).neg_pow, neg_neg, zpow_natCast, ← pow_mul,
      show 2*j*D.ℓ=(2*D.ℓ)*j by ring, pow_mul,
      original_root_power h27 D htwo w hw hb]
  have hpfield : -((U : K h27 D w)^2) = (T.q : K h27 D w)^(j : ℤ) := by
    simpa only [Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val] using
      congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) hp
  intro hz
  obtain ⟨n, hn⟩ := ((levelTate h27 D w hw N).thetaOdd_eq_zero_iff U).mp hz
  have hn' : (U : K h27 D w)^2 = (T.q : K h27 D w)^((N : ℤ)*n) := by
    change (U : K h27 D w)^2 = ((T.q ^ (N : ℕ) : (K h27 D w)ˣ) : K h27 D w)^n at hn
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast (T.q : K h27 D w) (N : ℕ),
      ← zpow_mul] at hn
    exact hn
  have he : (j : ℤ) = (N : ℤ)*n := by
    apply zpow_right_injective₀ T.norm_q_pos T.norm_lt_one.ne
    have hleft := congrArg norm hpfield
    have hright := congrArg norm hn'
    simp only [norm_zpow, norm_neg, norm_pow] at hleft hright
    exact hleft.symm.trans hright
  rw [he, ← hn'] at hpfield
  have htwozero : (2 : K h27 D w) * (U : K h27 D w)^2 = 0 := by
    linear_combination -hpfield
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ U.ne_zero)) htwozero

include hb in
/-- The original finite-level analytic quotient is a genuine nonzero scalar on
all retained marks. This alone asserts neither algebraicity nor global descent. -/
theorem levelQuotient_doubleUnit_ne_zero (N : ℕ+)
    (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    rawTheta h27 D w hw (doubleUnit h27 D htwo w z tau j) /
      (levelTate h27 D w hw N).thetaOdd (doubleUnit h27 D htwo w z tau j) ^ (N : ℕ) ≠ 0 := by
  apply div_ne_zero
  · rw [rawTheta_period h27 D htwo w hw hb z tau htau j]
    exact mul_ne_zero (zpow_ne_zero _ z.val.ne_zero)
      (rawTheta_tau_ne_zero h27 D w hw tau htau)
  · exact pow_ne_zero _ (levelTheta_doubleUnit_ne_zero h27 D htwo w hw hb N z tau htau j)

end Iut.SourceFaithful.GateANativeThetaEvaluation
#print axioms Iut.SourceFaithful.GateANativeThetaEvaluation.normalizedTheta_doubleUnit

#print axioms Iut.SourceFaithful.GateANativeThetaEvaluation.levelTate
#print axioms Iut.SourceFaithful.GateANativeThetaEvaluation.levelTheta_doubleUnit_ne_zero

#print axioms Iut.SourceFaithful.GateANativeThetaEvaluation.levelQuotient_doubleUnit_ne_zero

#print axioms Iut.SourceFaithful.GateANativeThetaEvaluation.originalHalfPeriod_square
#print axioms Iut.SourceFaithful.GateANativeThetaEvaluation.levelQuotient_eq_F
