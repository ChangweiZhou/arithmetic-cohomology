import SourceThetaDataCarrier
import ActualOriginalThetaQEvaluationPoints
import TateCurvesTheta.Theta.Inversion

/-!
# Genuine classical theta normalization on the original q parameter

EtTh Prop1.4(ii); IUTI Example3.2(ii),(iv); IUTII Remark2.5.1(i),(ii).
The actual signed odd theta SERIES is used, not an independent Gaussian value.
A genuine fourth-root unit is CONSTRUCTED from the ORIGINAL global field
condition sqrt(-1) in F (IUTI3.1a); every other fourth-root choice remains allowed.
The period-lift square is the original [ell] image of the actual point module.
This analytic calculation does NOT identify the series with the canonical EtTh
section-pair class, nor construct the source doubled-cover residue/evaluation map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaQEvaluationAnalytic
open NumberField WeierstrassCurve Iut.Anabelian TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
variable (hb : Iut.IsBadK D (D.V.sectFin w))

/-- Original constant-field inclusion through the SAME selected completion. -/
def constantEmbedding : D.F →+* K h27 D w :=
  (FinitePlace.embedding (D.V.sectFin w).maximalIdeal).comp (algebraMap D.F D.Kt)
/-- Original sqrt(-1) chosen from IUTI3.1(a), not an extra field-extension premise. -/
def fourthRootValue : K h27 D w :=
  constantEmbedding h27 D w D.global.sqrt_neg_one.choose

/-- Its square is proved from the original global-data condition. -/
theorem fourthRootValue_sq : fourthRootValue h27 D w ^ 2 = -1 := by
  rw [fourthRootValue,← map_pow,pow_two,← D.global.sqrt_neg_one.choose_spec]
  simp

/-- The actual original fourth-root value is nonzero. -/
theorem fourthRootValue_ne_zero : fourthRootValue h27 D w ≠ 0 := by
  intro h
  have hs := fourthRootValue_sq h27 D w
  rw [h,zero_pow (by decide)] at hs
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : K h27 D w) ≠ 0)) hs.symm

/-- Genuine original double-cover coordinate over the SAME completion. -/
def fourthRootUnit : (K h27 D w)ˣ :=
  Units.mk0 (fourthRootValue h27 D w) (fourthRootValue_ne_zero h27 D w)

/-- The chosen actual unit witnesses rationality of the required fourth-root lift. -/
theorem fourthRootUnit_sq : fourthRootUnit h27 D w ^ 2 = -1 := by
  apply Units.ext
  exact fourthRootValue_sq h27 D w

/-- The ACTUAL double-coordinate lift of the original j-th evaluation point. -/
def doubleUnit (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (j : ℕ) : (K h27 D w)ˣ := tau * z.val ^ (D.ℓ*j)

/-- Its square is the SAME original [ell]-covering image, including the minus sign. -/
theorem doubleUnit_square (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    doubleUnit h27 D htwo w z tau j ^ 2 =
      evaluationUnit h27 D htwo w z j ^ D.ℓ := by
  rw [doubleUnit,mul_pow,htau,evaluationUnit,(ell_odd h27 D).neg_pow]
  rw [← pow_mul,← pow_mul]
  rw [show D.ℓ*j*2 = 2*j*D.ℓ by ring]
  apply Units.ext
  simp

/-- Literal source odd signed theta series from the existing analytic library. -/
def rawTheta (u : (K h27 D w)ˣ) : K h27 D w :=
  (localTate h27 D w hw).t.thetaOdd u

/-- The distinguished fourth-root lift has nonzero theta value, rather than a cusp. -/
theorem rawTheta_tau_ne_zero (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) :
    rawTheta h27 D w hw tau ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := ((localTate h27 D w hw).t.thetaOdd_eq_zero_iff tau).mp h
  have ht : (tau : K h27 D w)^2 = -1 := by
    exact congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) htau
  rw [ht] at hn
  have hnNorm := congrArg norm hn
  simp only [norm_neg,norm_one,norm_zpow] at hnNorm
  have hn0 : n = 0 := (zpow_right_injective₀ (localTate h27 D w hw).norm_q_pos
    (localTate h27 D w hw).norm_q_lt_one.ne) (hnNorm.symm.trans (zpow_zero _).symm)
  rw [hn0,zpow_zero] at hn
  norm_num at hn

include hb in
/-- Actual period-lift evaluation, derived from the q-theta functional equation. -/
theorem rawTheta_period (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    rawTheta h27 D w hw (doubleUnit h27 D htwo w z tau j) =
      (z.val : K h27 D w) ^ (-((D.ℓ : ℤ)*(j:ℤ)^2)) * rawTheta h27 D w hw tau := by
  let T := (localTate h27 D w hw).t
  have hp : -(doubleUnit h27 D htwo w z tau j ^ 2) = T.q ^ (j:ℤ) * 1 := by
    rw [doubleUnit_square h27 D htwo w z tau htau,evaluationUnit,(ell_odd h27 D).neg_pow,
      neg_neg,mul_one,zpow_natCast,← pow_mul,
      show 2*j*D.ℓ=(2*D.ℓ)*j by ring,pow_mul,original_root_power h27 D htwo w hw hb]
  have hbase : -(tau ^ 2) = (1 : (K h27 D w)ˣ) := by rw [htau,neg_neg]
  have hq : (T.q : K h27 D w) = (z.val : K h27 D w) ^ (2*D.ℓ) := by
    exact (congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w))
      (original_root_power h27 D htwo w hw hb z)).symm
  have hexp : ((D.ℓ*j : ℕ):ℤ) - ((2*D.ℓ : ℕ):ℤ)*(thetaExp (j:ℤ)) =
      -((D.ℓ : ℤ)*(j:ℤ)^2) := by
    have h := two_mul_thetaExp (j:ℤ)
    push_cast
    linear_combination -(D.ℓ : ℤ) * h
  have hcoef : ((z.val : K h27 D w) ^ (D.ℓ*j)) *
      ((T.q : K h27 D w) ^ thetaExp (j:ℤ))⁻¹ =
      (z.val : K h27 D w) ^ (-((D.ℓ : ℤ)*(j:ℤ)^2)) := by
    rw [hq,← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_neg,
      ← zpow_add₀ z.val.ne_zero]
    congr 1
  unfold rawTheta
  rw [TateParameter.thetaOdd,hp,T.theta_zpow_q_smul 1 (j:ℤ),Units.val_one,one_zpow,mul_one]
  rw [TateParameter.thetaOdd,hbase,doubleUnit,Units.val_mul,Units.val_pow_eq_pow_val]
  calc
    _ = ((z.val : K h27 D w) ^ (D.ℓ*j) *
      ((T.q : K h27 D w)^thetaExp (j:ℤ))⁻¹) *
      ((tau : K h27 D w)*T.theta 1) := by ring
    _ = _ := by rw [hcoef]

/-- Standard normalization is actual division by the mu-minus lift's theta value. -/
def normalizedTheta (tau : (K h27 D w)ˣ) (u : (K h27 D w)ˣ) : K h27 D w :=
  rawTheta h27 D w hw u / rawTheta h27 D w hw tau

include hb in
/-- The prescribed reciprocal ell-th root has the actual original Gaussian power.
This derives the field equation from the SERIES; no Gaussian evaluation is an input. -/
theorem normalized_inverse_ell_equation (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    ((z.val : K h27 D w) ^ (j^2)) ^ D.ℓ =
      (normalizedTheta h27 D w hw tau (doubleUnit h27 D htwo w z tau j))⁻¹ := by
  rw [normalizedTheta,rawTheta_period h27 D htwo w hw hb z tau htau,
    mul_div_cancel_right₀ _ (rawTheta_tau_ne_zero h27 D w hw tau htau),
    ← zpow_neg,neg_neg,← pow_mul,← zpow_natCast]
  congr 1
  push_cast
  ring

include hb in
/-- Every reciprocal ell-th root choice is a true ell-th-root-of-unity twist. -/
theorem normalized_inverse_ell_twist (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ)
    (a : (K h27 D w)ˣ)
    (ha : (a : K h27 D w) ^ D.ℓ =
      (normalizedTheta h27 D w hw tau (doubleUnit h27 D htwo w z tau j))⁻¹) :
    (a / z.val^(j^2))^D.ℓ = 1 := by
  rw [div_pow]
  apply Units.ext
  simp only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_one]
  rw [ha,← normalized_inverse_ell_equation h27 D htwo w hw hb z tau htau j,
    div_self (pow_ne_zero _ (pow_ne_zero _ z.val.ne_zero))]

/-- Whole CLASSICAL standard-normalized value fiber, retaining both integral signs and every root.
It is defined by the ACTUAL normalized signed theta SERIES, not by its desired q value. -/
def standardInverseEllValues (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (j : ℕ) : Set (K h27 D w)ˣ :=
  {a | ∃ s : (K h27 D w)ˣ, s^2=1 ∧
    (a : K h27 D w) ^ D.ℓ =
      ((s : K h27 D w) * normalizedTheta h27 D w hw tau
        (doubleUnit h27 D htwo w z tau j))⁻¹}

include hb in
/-- The actual original Gaussian coefficient satisfies the SERIES equation, giving a value. -/
theorem original_value_mem (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ) :
    z.val^(j^2) ∈ standardInverseEllValues h27 D htwo w hw z tau j := by
  refine ⟨1,one_pow _,?_⟩
  simpa only [Units.val_one,one_mul,Units.val_pow_eq_pow_val] using
    normalized_inverse_ell_equation h27 D htwo w hw hb z tau htau j

include hb in
/-- The source's independent sign/root ambiguities give precisely genuine mu_(2ell) twists. -/
theorem standard_value_twist (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ)
    (a : (K h27 D w)ˣ)
    (ha : a ∈ standardInverseEllValues h27 D htwo w hw z tau j) :
    (a / z.val^(j^2))^(2*D.ℓ) = 1 := by
  obtain ⟨s,hs,ha⟩ := ha
  have he : a^D.ℓ = s⁻¹ * (z.val^(j^2))^D.ℓ := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,ha,mul_inv,
      Units.val_mul,Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val,normalized_inverse_ell_equation h27 D htwo w hw hb z tau htau j]
  have hsmall : (a / z.val^(j^2))^D.ℓ = s⁻¹ := by
    rw [div_pow,he,mul_div_cancel_right]
  rw [Nat.mul_comm 2 D.ℓ,pow_mul,hsmall,inv_pow,hs,inv_one]

include hb in
/-- At the original first evaluation point, EVERY actual normalized theta value is
an ORIGINAL q-root choice. No q membership is installed as an input. -/
theorem first_value_rootFiber (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)
    (a : (K h27 D w)ˣ)
    (ha : a ∈ standardInverseEllValues h27 D htwo w hw z tau 1) :
    a ∈ rootFiber D htwo (D.V.sectFin w) := by
  have h := standard_value_twist h27 D htwo w hw hb z tau htau 1 a ha
  norm_num only [one_pow,pow_one] at h
  have hp : a^(2*D.ℓ) = z.val^(2*D.ℓ) := by
    rw [div_pow,div_eq_one] at h
    exact h
  exact hp.trans z.property

include hb in
/-- Exact whole prescribed mu_(2ell) ambiguity of the actual normalized SERIES values. -/
theorem standard_value_iff (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (j : ℕ)
    (a : (K h27 D w)ˣ) :
    a ∈ standardInverseEllValues h27 D htwo w hw z tau j ↔
      (a / z.val^(j^2))^(2*D.ℓ) = 1 := by
  constructor
  · exact standard_value_twist h27 D htwo w hw hb z tau htau j a
  · intro h
    let r := a / z.val^(j^2)
    refine ⟨(r^D.ℓ)⁻¹,?_,?_⟩
    · rw [inv_pow,← pow_mul,Nat.mul_comm D.ℓ 2]
      exact inv_eq_one.mpr h
    · have hu : a^D.ℓ = r^D.ℓ * (z.val^(j^2))^D.ℓ := by
        rw [← mul_pow,div_mul_cancel]
      rw [mul_inv,Units.val_inv_eq_inv_val,inv_inv,
        ← normalized_inverse_ell_equation h27 D htwo w hw hb z tau htau j]
      exact congrArg (fun x : (K h27 D w)ˣ => (x : K h27 D w)) hu

include hb in
/-- Exact equality, not just one chosen witness: the first analytic value fiber is
ALL original q-root choices, with standard signs/roots still present. -/
theorem first_value_iff_rootFiber (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (a : (K h27 D w)ˣ) :
    a ∈ standardInverseEllValues h27 D htwo w hw z tau 1 ↔
      a ∈ rootFiber D htwo (D.V.sectFin w) := by
  constructor
  · exact first_value_rootFiber h27 D htwo w hw hb z tau htau a
  · intro ha
    apply (standard_value_iff h27 D htwo w hw hb z tau htau 1 a).mpr
    norm_num only [one_pow,pow_one]
    rw [div_pow,ha,z.property,div_self']

end Iut.SourceFaithful.ActualOriginalThetaQEvaluationAnalytic
