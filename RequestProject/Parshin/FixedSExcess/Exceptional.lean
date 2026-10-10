import RequestProject.Parshin.FixedSExcess.LTE

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.FixedSExcess
open CompactPlucker

/-- Extend the finite factorization support by zero to the fixed set {2,3,5}. -/
lemma exceptional_cost_fixed (n : ℕ) :
    exceptionalCost n=(padicValNat 2 n:ℝ)*Real.log 2+
      (padicValNat 3 n:ℝ)*Real.log 3+(padicValNat 5 n:ℝ)*Real.log 5 := by
  classical
  have hf : n.factorization.support.filter (fun p => p ∈ exceptionalPrimes)=
      exceptionalPrimes.filter (fun p => p ∈ n.factorization.support) := by
    ext p
    simp [and_comm]
  unfold exceptionalCost
  rw [←Finset.sum_filter,hf,Finset.sum_filter]
  have hh : (∑ p ∈ exceptionalPrimes,
      if p ∈ n.factorization.support then (n.factorization p:ℝ)*Real.log (p:ℝ) else 0)=
      ∑ p ∈ exceptionalPrimes, (n.factorization p:ℝ)*Real.log (p:ℝ) := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ n.factorization.support
    · simp only [if_pos hp]
    · have hz : n.factorization p=0 := by
        by_contra h
        exact hp (Finsupp.mem_support_iff.mpr h)
      simp only [if_neg hp,hz,Nat.cast_zero,zero_mul]
  rw [hh]
  norm_num [exceptionalPrimes,Nat.factorization_def n Nat.prime_two,
    Nat.factorization_def n (by decide : Nat.Prime 3),
    Nat.factorization_def n (by decide : Nat.Prime 5),add_assoc]

lemma exceptional_zeros (N : ℕ) (hN : N ≠ 0) :
    (∀ i : Fin 4, padicValNat 5 (fourForms (5^N) i)=0) ∧
    padicValNat 2 (2*5^N+1)=0 ∧ padicValNat 3 (3*5^N+1)=0 ∧
    padicValNat 3 (5*5^N+3)=0 := by
  have hx := five_pow_ge N hN
  have hm5 : 5^N%5=0 := by
    cases N with
    | zero => contradiction
    | succ n => simp [pow_succ,Nat.mul_mod]
  have hm2 : 5^N%2=1 := by rw [Nat.pow_mod]; norm_num
  have hm3 : 5^N%3 ≠ 0 := by
    intro hm
    have h : 3 ∣ 5 := (show Nat.Prime 3 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hm)
    norm_num at h
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    fin_cases i <;> simp [fourForms] at hm <;> omega
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega
  · apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hm := Nat.mod_eq_zero_of_dvd hd
    omega

/-- Exact exceptional-prime formula, with LTE proved internally. -/
theorem weighted_exceptional_formula (N : ℕ) (hN : N ≠ 0) :
    weightedExceptional N =
      (2*(2+(padicValNat 2 N:ℝ))+6*(padicValNat 2 (3*5^N+1):ℝ)+
        4*(padicValNat 2 (5*5^N+3):ℝ))*Real.log 2+
      (2*(if Even N then 1+(padicValNat 3 N:ℝ) else 0)+
        (padicValNat 3 (2*5^N+1):ℝ))*Real.log 3 := by
  obtain ⟨h5,h2,h31,h33⟩ := exceptional_zeros N hN
  unfold weightedExceptional fourWeights
  simp only [Fin.sum_univ_succ]
  simp only [exceptional_cost_fixed,h5,mul_zero,add_zero]
  simp [fourForms] at h5 ⊢
  rw [two_lte N hN,three_lte N hN,h2,h31,h33]
  push_cast
  by_cases he : Even N <;> simp [he] <;> ring

end ArithCoh.Parshin.FixedSExcess
