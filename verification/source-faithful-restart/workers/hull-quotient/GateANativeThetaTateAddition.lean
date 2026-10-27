import GateANativeThetaTateAdditionFactor
import GateANativeThetaTateShiftedLimit
import TateCurvesTheta.Theta.Inversion

/-! SOURCE ONLY. Construct the ACTUAL normalized Tate theta addition identity
from weight-space division and the pinned identity pole limit. No desired
addition/multiplication/model equality is an input. Original multiplication
hMult is not claimed merely by this addition formula. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateAddition
open Filter Topology TateCurvesTheta
open GateAKernels.ThetaTriple GateANativeThetaTateAdditionFactor
open GateANativeThetaTatePoleNormalization GateANativeThetaTateShiftedLimit
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

/-- The scalar of the genuine weight-space factorization has EXACT Euler
normalization, derived from the actual pole/witness limits. -/
theorem exists_normalized_X_difference_factor (v : Kˣ)
    (hv : ∀ n : ℤ,(T.q : K)^n*(v : K)≠1) :
    ∃ c : K,(∀ u : Kˣ,(∀ n : ℤ,(T.q : K)^n*(u : K)≠1) →
      (T.X u-T.X v)*T.theta (-u)^2 = c*T.theta (-v⁻¹*u)*T.theta (-v*u)) ∧
      c*(v : K)*T.theta (-v)^2=-(euler (T.q : K)^6) := by
  obtain ⟨c,hc⟩ := exists_X_difference_factor T v hv
  have ht0 : Tendsto (fun m : ℕ => T.theta (-(T.sphereWitness m))) atTop (𝓝 0) := by
    simpa only [neg_one_mul,T.theta_neg_one] using
      theta_mul_sphereWitness_tendsto T (-1 : Kˣ)
  have hl : Tendsto (fun m : ℕ =>
      (T.X (T.sphereWitness m)-T.X v)*T.theta (-(T.sphereWitness m))^2)
      atTop (𝓝 (euler (T.q : K)^6)) := by
    have h := (X_thetaSq_identity_tendsto T).sub ((ht0.pow 2).const_mul (T.X v))
    simpa only [zero_pow (by decide : 2≠0),mul_zero,sub_zero,sub_mul] using h
  have hr : Tendsto (fun m : ℕ =>
      c*T.theta (-v⁻¹*T.sphereWitness m)*T.theta (-v*T.sphereWitness m)) atTop
      (𝓝 (c*T.theta (-v⁻¹)*T.theta (-v))) :=
    (tendsto_const_nhds.mul (theta_mul_sphereWitness_tendsto T (-v⁻¹))).mul
      (theta_mul_sphereWitness_tendsto T (-v))
  have hr' : Tendsto (fun m : ℕ =>
      (T.X (T.sphereWitness m)-T.X v)*T.theta (-(T.sphereWitness m))^2)
      atTop (𝓝 (c*T.theta (-v⁻¹)*T.theta (-v))) :=
    hr.congr (fun m => (hc (T.sphereWitness m) (T.sphereWitness_off_orbit m)).symm)
  have hconstant := tendsto_nhds_unique hl hr'
  have hunit : (-v)⁻¹=-v⁻¹ := by
    ext
    simp
  have hinv : T.theta (-v⁻¹)=-(v : K)*T.theta (-v) := by
    have h := T.theta_inv (-v)
    rw [hunit,Units.val_neg] at h
    exact h
  rw [hinv] at hconstant
  refine ⟨c,hc,?_⟩
  linear_combination hconstant

/-- Exact multiplied normalized addition, valid when u,v themselves are off
identity; u*v and u/v may be cusps (zeros retained, no cancellation there). -/
theorem normalized_theta_addition (u v : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1)
    (hv : ∀ n : ℤ,(T.q : K)^n*(v : K)≠1) :
    (v : K)*(T.X v-T.X u)*T.theta (-u)^2*T.theta (-v)^2 =
      euler (T.q : K)^6*T.theta (-(u*v))*T.theta (-(u/v)) := by
  obtain ⟨c,hfactor,hconstant⟩ := exists_normalized_X_difference_factor T v hv
  have hf := hfactor u hu
  have h1 : -v⁻¹*u=-(u/v) := by
    apply Units.ext
    simp only [Units.val_mul,Units.val_neg,Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,div_eq_mul_inv]
    ring
  have h2 : -v*u=-(u*v) := by
    apply Units.ext
    simp only [Units.val_mul,Units.val_neg]
    ring
  rw [h1,h2] at hf
  linear_combination -((v : K)*T.theta (-v)^2)*hf -
    (T.theta (-(u/v))*T.theta (-(u*v)))*hconstant

/-- Same identity in the exact sigma convention D(u)=u theta(-u). -/
theorem normalized_sigma_addition (u v : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1)
    (hv : ∀ n : ℤ,(T.q : K)^n*(v : K)≠1) :
    (T.X v-T.X u)*((u : K)*T.theta (-u))^2*((v : K)*T.theta (-v))^2 =
      euler (T.q : K)^6*(v : K)*
        (((u*v : Kˣ) : K)*T.theta (-(u*v)))*
        (((u/v : Kˣ) : K)*T.theta (-(u/v))) := by
  calc
    _ = (u : K)^2*(v : K)*
        ((v : K)*(T.X v-T.X u)*T.theta (-u)^2*T.theta (-v)^2) := by ring
    _ = (u : K)^2*(v : K)*
        (euler (T.q : K)^6*T.theta (-(u*v))*T.theta (-(u/v))) := by
      rw [normalized_theta_addition T u v hu hv]
    _ = _ := by
      simp only [Units.val_mul,Units.val_div_eq_div_val]
      field_simp [v.ne_zero]
      <;> ring

end Iut.SourceFaithful.GateANativeThetaTateAddition
#print axioms Iut.SourceFaithful.GateANativeThetaTateAddition.exists_normalized_X_difference_factor
#print axioms Iut.SourceFaithful.GateANativeThetaTateAddition.normalized_theta_addition
#print axioms Iut.SourceFaithful.GateANativeThetaTateAddition.normalized_sigma_addition
