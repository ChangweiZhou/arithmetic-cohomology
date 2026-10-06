module
public import RequestProject.Parshin.AllPrime.Hensel
public import RequestProject.Parshin.K4Pencil.BadPrimes
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil

theorem five_mem_badPrimes : 5 ∈ badPrimes := by
  norm_num [badPrimes,Nat.mem_primeFactors,B,T₀,R₀]

theorem exceptionalCost_five_lower (n : ℤ) :
    (padicValInt 5 (D n):ℝ)*Real.log 5 ≤ exceptionalCost badPrimes n := by
  unfold exceptionalCost
  have h := Finset.single_le_sum (s := badPrimes)
    (f := fun p => (padicValInt p (D n):ℝ)*Real.log (p:ℝ))
    (a := 5) ?_ five_mem_badPrimes
  · simpa using h
  · intro p hp
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    exact_mod_cast (badPrimes_prime hp).one_le

theorem exceptionalCost_unbounded (R : ℝ) (N : ℤ) :
    ∃ n : ℤ, N ≤ n ∧ D n ≠ 0 ∧ R < exceptionalCost badPrimes n := by
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (R/Real.log 5)
  let j := max k 1
  have hj : 1 ≤ j := le_max_right _ _
  have hkj : (k:ℝ) ≤ j := by exact_mod_cast le_max_left k 1
  have hR : R < (j:ℝ)*Real.log 5 := by
    have h := (div_lt_iff₀ hlog).mp hk
    nlinarith
  rcases five_valuation_beyond_threshold j hj N with ⟨n,hn,hD,hval⟩
  refine ⟨n,hn,hD,?_⟩
  have h := exceptionalCost_five_lower n
  rw [hval] at h
  exact lt_of_lt_of_le hR h
end ArithCoh.Parshin.AllPrime
