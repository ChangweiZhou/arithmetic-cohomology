import GateANativeThetaTateAddition
import GateANativeThetaTateCoordinateDerivative

/-! SOURCE ONLY. Genuine standard psi2 base from normalized addition and the
CONSTRUCTED whole pinned X derivative. Use v_m=u*sphereWitness_m; eventual
off-orbit is derived from the actual denominator ball. D(u²) is allowed0,
so original commonzero2torsion is included. No psi2/addition/derivative premise. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTatePsiTwo
open Filter Topology TateCurvesTheta
open GateAKernels.ThetaTriple GateANativeThetaTateAddition
open GateANativeThetaTateCoordinateDerivative GateANativeThetaTateDerivativeDenominators
open GateANativeThetaTatePoleNormalization GateANativeThetaTateShiftedLimit
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

def unitSigma (u : Kˣ) : K := (u : K)*T.theta (-u)

private theorem witness_ne_one (m : ℕ) : (T.sphereWitness m : K)≠1 := by
  intro h
  have hh := congrArg (fun x : K => x-1) h
  simp only [T.sphereWitness_val,add_sub_cancel_left,sub_self] at hh
  exact pow_ne_zero (m+1) T.q.ne_zero hh

theorem unitSigma_mulWitness_tendsto (a : Kˣ) :
    Tendsto (fun m : ℕ => unitSigma T (a*T.sphereWitness m)) atTop (𝓝 (unitSigma T a)) := by
  have hp : Tendsto (fun m : ℕ => ((a*T.sphereWitness m : Kˣ) : K)) atTop (𝓝 (a : K)) := by
    simpa only [Units.val_mul,mul_one] using (tendsto_const_nhds.mul (sphereWitness_tendsto T))
  have ht : Tendsto (fun m : ℕ => T.theta (-(a*T.sphereWitness m))) atTop (𝓝 (T.theta (-a))) := by
    simpa only [neg_mul] using theta_mul_sphereWitness_tendsto T (-a)
  simpa only [unitSigma] using hp.mul ht

private theorem unitSigma_inv (w : Kˣ) : unitSigma T w⁻¹=-T.theta (-w) := by
  have he : (-w)⁻¹=-w⁻¹ := by ext;simp
  have hi := T.theta_inv (-w)
  rw [he,Units.val_neg] at hi
  unfold unitSigma
  rw [hi,Units.val_inv_eq_inv_val]
  calc
    _ = -((w : K)⁻¹*(w : K))*T.theta (-w) := by ring
    _ = _ := by rw [inv_mul_cancel₀ w.ne_zero,one_mul]

/-- Only the derivative at1 is needed; no derivative at u² is postulated. -/
theorem unitSigma_invWitness_gap_tendsto (u : Kˣ) :
    Tendsto (fun m : ℕ => unitSigma T (T.sphereWitness m)⁻¹ /
      (((u*T.sphereWitness m : Kˣ) : K)-(u : K))) atTop
      (𝓝 (-(euler (T.q : K)^3)/(u : K))) := by
  have h' : Tendsto (fun m : ℕ => (-(u : K)⁻¹)*
      (T.theta (-(T.sphereWitness m))/((T.sphereWitness m : K)-1))) atTop
      (𝓝 ((-(u : K)⁻¹)*(euler (T.q : K)^3))) :=
    tendsto_const_nhds.mul (theta_identitySlope_tendsto T)
  have hc : (-(u : K)⁻¹)*(euler (T.q : K)^3)=-(euler (T.q : K)^3)/(u : K) := by
    simp only [div_eq_mul_inv,neg_mul,mul_comm]
  rw [hc] at h'
  apply h'.congr
  intro m
  rw [unitSigma_inv,Units.val_mul]
  have hg : (T.sphereWitness m : K)-1≠0 := sub_ne_zero.mpr (witness_ne_one T m)
  field_simp [u.ne_zero,hg]
  <;> ring

/-- Actual standard psi2 sigma formula, multiplied so both sides may vanish.
The original norm1 commonzero has psi2=0 and D(u²)=0; no division by either. -/
theorem standard_psi2_sigma (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    (T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u)*(unitSigma T u)^4 =
      -(euler (T.q : K)^9)*(u : K)*unitSigma T (u^2) := by
  let v : ℕ→Kˣ := fun m => u*T.sphereWitness m
  let ψ := (T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u)
  have hvlim : Tendsto (fun m : ℕ => (v m : K)) atTop (𝓝 (u : K)) := by
    simpa only [v,Units.val_mul,mul_one] using (tendsto_const_nhds.mul (sphereWitness_tendsto T))
  have hvne (m : ℕ) : (v m : K)≠(u : K) := by
    intro h
    have hh : (T.sphereWitness m : K)=1 :=
      mul_left_cancel₀ u.ne_zero (by simpa only [v,Units.val_mul,mul_one] using h)
    exact witness_ne_one T m hh
  have hpunct : Tendsto (fun m : ℕ => (v m : K)) atTop (𝓝[≠] (u : K)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hvlim,Eventually.of_forall hvne⟩
  have hX : Tendsto (fun m : ℕ => (T.X (v m)-T.X u)/((v m : K)-(u : K))) atTop (𝓝 (ψ/(u : K))) := by
    have h := (xCoordinateField_hasDerivAt_psi2 T u hu).tendsto_slope.comp hpunct
    have heq : slope (xCoordinateField T) (u : K) ∘ (fun m : ℕ => (v m : K)) =
        (fun m : ℕ => (T.X (v m)-T.X u)/((v m : K)-(u : K))) := by
      funext m
      rw [Function.comp_apply,slope_def_field,xCoordinateField_unit,xCoordinateField_unit]
    rw [heq] at h
    exact h
  obtain ⟨δ,hδ,hball⟩ := exists_uniform_denominatorBall T u hu
  have hv_orbit : ∀ᶠ m : ℕ in atTop,∀ n : ℤ,(T.q : K)^n*(v m : K)≠1 := by
    have he := (Metric.tendsto_nhds.mp hvlim) _ hδ
    filter_upwards [he] with m hm
    have hh : ‖(v m : K)-(u : K)‖<δ := by simpa only [dist_eq_norm] using hm
    intro n
    have hn : 1-(T.q : K)^n*(v m : K)≠0 := by
      apply norm_pos_iff.mp
      have hb := (hball ((v m : K)-(u : K)) hh).2 n
      rw [show (u : K)+((v m : K)-(u : K))=(v m : K) by ring] at hb
      rw [hb]
      exact norm_pos_iff.mpr (T.one_sub_qzpow_mul_ne_zero hu n)
    exact (sub_ne_zero.mp hn).symm
  have hq (m : ℕ) : u/v m=(T.sphereWitness m)⁻¹ := by
    dsimp [v]
    group
  have hDprod : Tendsto (fun m : ℕ => unitSigma T (u*v m)) atTop (𝓝 (unitSigma T (u^2))) := by
    simpa only [v,pow_two,mul_assoc] using unitSigma_mulWitness_tendsto T (u^2)
  have hDgap : Tendsto (fun m : ℕ => unitSigma T (u/v m)/((v m : K)-(u : K))) atTop
      (𝓝 (-(euler (T.q : K)^3)/(u : K))) := by
    simpa only [hq,v] using unitSigma_invWitness_gap_tendsto T u
  have hL := (hX.mul_const ((unitSigma T u)^2)).mul ((unitSigma_mulWitness_tendsto T u).pow 2)
  have hconst : Tendsto (fun _m : ℕ => euler (T.q : K)^6) atTop (𝓝 (euler (T.q : K)^6)) :=
    tendsto_const_nhds
  have hR' : Tendsto (fun m : ℕ => euler (T.q : K)^6*(v m : K)*unitSigma T (u*v m)*
      (unitSigma T (u/v m)/((v m : K)-(u : K)))) atTop
      (𝓝 ((euler (T.q : K)^6*(u : K)*unitSigma T (u^2))*(-(euler (T.q : K)^3)/(u : K)))) :=
    ((hconst.mul hvlim).mul hDprod).mul hDgap
  have he : ∀ᶠ m : ℕ in atTop,
      ((T.X (v m)-T.X u)/((v m : K)-(u : K)))*(unitSigma T u)^2*(unitSigma T (v m))^2 =
      euler (T.q : K)^6*(v m : K)*unitSigma T (u*v m)*
        (unitSigma T (u/v m)/((v m : K)-(u : K))) := by
    filter_upwards [hv_orbit] with m hm
    have h := normalized_sigma_addition T u (v m) hu hm
    change (T.X (v m)-T.X u)*(unitSigma T u)^2*(unitSigma T (v m))^2 =
      euler (T.q : K)^6*(v m : K)*unitSigma T (u*v m)*unitSigma T (u/v m) at h
    have hd := congrArg (fun a : K => a/((v m : K)-(u : K))) h
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hd
  have hlimit := tendsto_nhds_unique hL (hR'.congr' he.symm)
  have hf := congrArg (fun a : K => (u : K)*a) hlimit
  have hleft : (u : K)*((ψ/(u : K))*(unitSigma T u)^2*(unitSigma T u)^2)=ψ*(unitSigma T u)^4 := by
    field_simp [u.ne_zero]
    <;> ring
  have hright : (u : K)*((euler (T.q : K)^6*(u : K)*unitSigma T (u^2))*(-(euler (T.q : K)^3)/(u : K))) =
      -(euler (T.q : K)^9)*(u : K)*unitSigma T (u^2) := by
    field_simp [u.ne_zero]
    <;> ring
  rw [hleft,hright] at hf
  exact hf

end Iut.SourceFaithful.GateANativeThetaTatePsiTwo
#print axioms Iut.SourceFaithful.GateANativeThetaTatePsiTwo.unitSigma
#print axioms Iut.SourceFaithful.GateANativeThetaTatePsiTwo.unitSigma_mulWitness_tendsto
#print axioms Iut.SourceFaithful.GateANativeThetaTatePsiTwo.unitSigma_invWitness_gap_tendsto
#print axioms Iut.SourceFaithful.GateANativeThetaTatePsiTwo.standard_psi2_sigma
