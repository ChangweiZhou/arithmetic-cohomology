import GateANativeThetaTatePoleNormalization
import Mathlib.Analysis.Normed.Group.Tannery

/-! SOURCE ONLY. Shifted pinned theta limits along the EXISTING sphere
witnesses, derived by a summable geometric majorant. No theta-continuity or
addition identity is postulated. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateShiftedLimit
open Filter Topology TateCurvesTheta
open GateAKernels.ThetaTriple GateANativeThetaTatePoleNormalization
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

theorem theta_mul_sphereWitness_tendsto (c : Kˣ) :
    Tendsto (fun m : ℕ => T.theta (c*T.sphereWitness m)) atTop (𝓝 (T.theta c)) := by
  have hsum := summable_norm_theta_terms (T.q : K) (c : K)
    T.q.ne_zero T.norm_lt_one c.ne_zero
  have hlim : ∀ n : ℤ,Tendsto (fun m : ℕ =>
      (T.q : K)^tri n*((c : K)*(T.sphereWitness m : K))^n) atTop
      (𝓝 ((T.q : K)^tri n*(c : K)^n)) := by
    intro n
    have hprod : Tendsto (fun m : ℕ => (c : K)*(T.sphereWitness m : K)) atTop (𝓝 (c : K)) := by
      simpa only [mul_one] using (tendsto_const_nhds.mul (sphereWitness_tendsto T))
    exact tendsto_const_nhds.mul (hprod.zpow₀ n (Or.inl c.ne_zero))
  have hbound : ∀ᶠ m : ℕ in atTop,∀ n : ℤ,
      ‖(T.q : K)^tri n*((c : K)*(T.sphereWitness m : K))^n‖ ≤
        ‖(T.q : K)^tri n*(c : K)^n‖ := by
    refine Eventually.of_forall fun m n => le_of_eq ?_
    have hw : ‖(T.sphereWitness m : K)‖=1 := by
      rw [T.sphereWitness_val]
      exact T.norm_one_add_qpow m
    simp only [norm_mul,norm_zpow,hw,mul_one]
  have h := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  simpa only [TateParameter.theta,TateParameter.thetaTerm,tri,thetaExp,Units.val_mul] using h

end Iut.SourceFaithful.GateANativeThetaTateShiftedLimit
#print axioms Iut.SourceFaithful.GateANativeThetaTateShiftedLimit.theta_mul_sphereWitness_tendsto
