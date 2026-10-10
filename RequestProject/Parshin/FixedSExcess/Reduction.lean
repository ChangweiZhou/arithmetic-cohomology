import RequestProject.Parshin.FixedSExcess.YuInput

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FixedSExcess
open CompactPlucker

/-- The fixed-prime estimate is derived from three rational logarithmic forms,
not supplied as a bound on the final exceptional cost. Conditional on Yu input. -/
theorem fixed_exceptional_bound (yu : YuFixedPrimeInput) :
    ∃ C : ℝ, 0≤C ∧ ∀ N : ℕ, N ≠ 0 →
      weightedExceptional N≤C*logarithmicScale N := by
  obtain ⟨C1,C2,C3,hC1,hC2,hC3,hres⟩ := residual_bounds yu
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0<Real.log 3 := Real.log_pos (by norm_num)
  let C := 12+(6*C1+4*C2)*Real.log 2+C3*Real.log 3
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N hN
  obtain ⟨ha,hb,hc⟩ := hres N hN
  have hlog2 := log_two_le_scale N
  have hv2 := valuation_log_bound 2 N Nat.prime_two hN
  have hv3 := valuation_log_bound 3 N (by decide) hN
  norm_num only [Nat.cast_ofNat] at hv2 hv3
  have hlog3 : Real.log 3≤2*logarithmicScale N := by
    have ht := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤4)
    have h4 : Real.log 4=2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
    rw [h4] at ht
    linarith
  have hp : 0<logarithmicScale N := scale_pos N
  have hpar : (if Even N then 1+(padicValNat 3 N:ℝ) else 0)*Real.log 3≤
      3*logarithmicScale N := by
    by_cases he : Even N
    · rw [if_pos he]; nlinarith
    · rw [if_neg he,zero_mul]; positivity
  have hA := mul_le_mul_of_nonneg_right ha h2.le
  have hB := mul_le_mul_of_nonneg_right hb h2.le
  have hC := mul_le_mul_of_nonneg_right hc h3.le
  rw [weighted_exceptional_formula N hN]
  dsimp [C]
  nlinarith

/-- The paper's balanced radical-plus-excess estimate, with its unproved
external arithmetic input visible in the theorem signature. -/
theorem balanced_fixed_prime_estimate (yu : YuFixedPrimeInput) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, N ≠ 0 →
      |weightedRadical N+weightedExcess N-mainSize N|≤C*logarithmicScale N := by
  obtain ⟨C,hC,hbound⟩ := fixed_exceptional_bound yu
  exact ⟨39+C,by linarith,fun N hN => radical_excess_error N hN C (hbound N hN)⟩

/-- A genuinely new moving-prime saving would give the desired linear radical
bound. The saving remains an explicit hypothesis, not a consequence of Yu. -/
theorem radical_bound_from_saving (yu : YuFixedPrimeInput) (eta A : ℝ)
    (hsave : ∀ N : ℕ, N ≠ 0 →
      weightedExcess N≤mainSize N-eta*(N:ℝ)+A*logarithmicScale N) :
    ∃ B : ℝ, ∀ N : ℕ, N ≠ 0 →
      eta*(N:ℝ)-B*logarithmicScale N≤weightedRadical N := by
  obtain ⟨C,_,hb⟩ := balanced_fixed_prime_estimate yu
  exact ⟨A+C,fun N hN => (moving_saving_reduction N eta A C (hb N hN)).1 (hsave N hN)⟩

end ArithCoh.Parshin.FixedSExcess
