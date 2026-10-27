import Iut.SourceFaithful.Algebra.DivisionThetaMultiplication
import TateCurvesTheta.TateCurve.AbelStep
import TateCurvesTheta.TateCurve.SphereBounds

/-! SOURCE ONLY. Actual normalized pole limit at the identity, using the
EXISTING canonical sphere witnesses, pinned Tate X and checked D'(1)=Cq^3.
This is the concrete constant needed by theta addition, not a supplied addition
or multiplication identity and not a new source/model/marked-fibre premise. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTatePoleNormalization
open Filter Topology TateCurvesTheta
open GateAKernels.DivisionThetaMultiplication GateAKernels.ThetaTriple
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

private theorem qsuccessor_tendsto :
    Tendsto (fun n : ℕ => (T.q : K)^(n+1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one T.norm_lt_one).mul_const (T.q : K)
  simpa only [pow_succ,zero_mul] using h

theorem sphereWitness_tendsto :
    Tendsto (fun n : ℕ => (T.sphereWitness n : K)) atTop (𝓝 1) := by
  simpa only [T.sphereWitness_val,add_zero] using
    (tendsto_const_nhds.add (qsuccessor_tendsto T))

/-- Literal double-pole coefficient1 of the pinned X, not merely its norm. -/
theorem X_doublePole_tendsto :
    Tendsto (fun n : ℕ => ((T.sphereWitness n : K)-1)^2*T.X (T.sphereWitness n))
      atTop (𝓝 1) := by
  have herr (n : ℕ) :
      ‖((T.sphereWitness n : K)-1)^2*T.X (T.sphereWitness n)-(T.sphereWitness n : K)‖ ≤
      ‖(T.q : K)^(n+1)‖^2*‖(T.q : K)‖ := by
    have hg : (T.sphereWitness n : K)-1≠0 := by
      rw [T.sphereWitness_val,add_sub_cancel_left]
      exact pow_ne_zero _ T.q.ne_zero
    have hs : ((T.sphereWitness n : K)-1)^2*T.X (T.sphereWitness n)-(T.sphereWitness n : K) =
        ((T.sphereWitness n : K)-1)^2*
          (T.X (T.sphereWitness n)-(T.sphereWitness n : K)/(1-(T.sphereWitness n : K))^2) := by
      have hneg : 1-(T.sphereWitness n : K)≠0 := by
        exact sub_ne_zero.mpr (sub_ne_zero.mp hg).symm
      field_simp [hneg]
      <;> ring
    rw [hs,norm_mul,norm_pow,T.sphereWitness_val,add_sub_cancel_left]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact T.norm_X_sub_node_le (by rw [T.sphereWitness_val];exact T.norm_one_add_qpow n)
  have hb : Tendsto (fun n : ℕ => ‖(T.q : K)^(n+1)‖^2*‖(T.q : K)‖) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_pow (by decide : 2≠0),zero_mul] using
      ((qsuccessor_tendsto T).norm.pow 2).mul_const ‖(T.q : K)‖
  have he := squeeze_zero_norm herr hb
  have h := he.add (sphereWitness_tendsto T)
  simpa only [sub_add_cancel,zero_add] using h

private theorem kernel_theta_unit (u : Kˣ) :
    GateAKernels.Task1.theta (T.q : K) (u : K)=T.theta u := rfl

/-- The exact theta slope Cq^3 along the SAME actual sphere witnesses. -/
theorem theta_identitySlope_tendsto :
    Tendsto (fun n : ℕ => T.theta (-(T.sphereWitness n))/((T.sphereWitness n : K)-1))
      atTop (𝓝 (euler (T.q : K)^3)) := by
  have hne (n : ℕ) : (T.sphereWitness n : K)≠1 := by
    intro h
    have hh := congrArg (fun x : K => x-1) h
    simp only [T.sphereWitness_val,add_sub_cancel_left,sub_self] at hh
    exact pow_ne_zero (n+1) T.q.ne_zero hh
  have hpunct : Tendsto (fun n : ℕ => (T.sphereWitness n : K)) atTop (𝓝[≠] (1 : K)) :=
    tendsto_nhdsWithin_iff.mpr ⟨sphereWitness_tendsto T,Eventually.of_forall hne⟩
  have hD0 : Dmul (T.q : K) 1=0 := by
    rw [D_eq_sigma (T.q : K) 1 T.q.ne_zero T.norm_lt_one one_ne_zero]
    ring
  have hD : Tendsto (fun n : ℕ => Dmul (T.q : K) (T.sphereWitness n : K)/
      ((T.sphereWitness n : K)-1)) atTop (𝓝 (euler (T.q : K)^3)) := by
    have h := (hasDerivAt_D_one (T.q : K) T.q.ne_zero T.norm_lt_one).tendsto_slope.comp hpunct
    have heq : slope (Dmul (T.q : K)) 1 ∘ (fun n : ℕ => (T.sphereWitness n : K)) =
        (fun n : ℕ => Dmul (T.q : K) (T.sphereWitness n : K)/((T.sphereWitness n : K)-1)) := by
      funext n
      rw [Function.comp_apply,slope_def_field,hD0,sub_zero]
    rw [heq] at h
    exact h
  have h := hD.div (sphereWitness_tendsto T) one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro n
  change (Dmul (T.q : K) (T.sphereWitness n : K)/((T.sphereWitness n : K)-1))/
    (T.sphereWitness n : K) = T.theta (-(T.sphereWitness n))/((T.sphereWitness n : K)-1)
  unfold Dmul
  have ht : GateAKernels.Task1.theta (T.q : K) (-(T.sphereWitness n : K)) =
      T.theta (-(T.sphereWitness n)) := by
    simpa only [Units.val_neg] using kernel_theta_unit T (-(T.sphereWitness n))
  rw [ht,div_div,mul_comm ((T.sphereWitness n : K)-1) (T.sphereWitness n : K)]
  exact mul_div_mul_left (T.theta (-(T.sphereWitness n)))
    ((T.sphereWitness n : K)-1) (T.sphereWitness n).ne_zero

/-- Genuine normalized value of the pole-cleared global X-family at identity.
No arbitrary scalar constant remains in this limit. -/
theorem X_thetaSq_identity_tendsto :
    Tendsto (fun n : ℕ => T.X (T.sphereWitness n)*T.theta (-(T.sphereWitness n))^2)
      atTop (𝓝 (euler (T.q : K)^6)) := by
  have h := (X_doublePole_tendsto T).mul ((theta_identitySlope_tendsto T).pow 2)
  have hc : (1 : K)*(euler (T.q : K)^3)^2=euler (T.q : K)^6 := by ring
  rw [hc] at h
  apply h.congr
  intro n
  have hg : (T.sphereWitness n : K)-1≠0 := by
    rw [T.sphereWitness_val,add_sub_cancel_left]
    exact pow_ne_zero _ T.q.ne_zero
  field_simp [hg]
  <;> ring

end Iut.SourceFaithful.GateANativeThetaTatePoleNormalization
#print axioms Iut.SourceFaithful.GateANativeThetaTatePoleNormalization.sphereWitness_tendsto
#print axioms Iut.SourceFaithful.GateANativeThetaTatePoleNormalization.X_doublePole_tendsto
#print axioms Iut.SourceFaithful.GateANativeThetaTatePoleNormalization.theta_identitySlope_tendsto
#print axioms Iut.SourceFaithful.GateANativeThetaTatePoleNormalization.X_thetaSq_identity_tendsto
