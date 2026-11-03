import RequestProject.Parshin.MovingPrime.Cyclotomic
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.MovingPrime
open CompactPlucker
open scoped BigOperators

lemma radicalLog_nonneg (n:ℕ) : 0≤radicalLog n := by
  unfold radicalLog
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact le_rfl
  · apply Real.log_nonneg
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- Sum formula used by the order ladder, uniform in the number of levels. -/
lemma level_sum (k:ℕ) (hk:1≤k) :
    2*(∑ r ∈ Finset.Ico 1 k, ((r+1:ℕ):ℝ))=(k:ℝ)*((k:ℝ)+1)-2 := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, Nat.cast_add, Nat.cast_one]
    push_cast at ih ⊢
    nlinarith

/-- The elementary subsequence lower bound on the actual first-form radical. -/
theorem first_radical_ladder (k N:ℕ) (hk:2≤k) (hN:N ≠ 0) (hd:2^k ∣ N) :
    ((k:ℝ)*((k:ℝ)+1)-2)*Real.log 2 ≤ 2*radicalLog (5^N-1) := by
  classical
  let Q : ℕ→ℕ := fun r => if hr:1≤r then (moving_ladder_prime r hr).choose else 2
  have hQ : ∀ r, 1≤r → (Q r).Prime ∧ Q r ∉ exceptionalPrimes ∧
      Q r ∣ ladderFactor r ∧ 2^(r+1)+1≤Q r := by
    intro r hr
    obtain ⟨a,b,c,d,e⟩ := (moving_ladder_prime r hr).choose_spec
    simpa only [Q,dif_pos hr] using And.intro a (And.intro b (And.intro c d))
  have hinj : Set.InjOn Q (↑(Finset.Ico 1 k):Set ℕ) := by
    intro r hr t ht heq
    obtain ⟨hqr,hsr,hdr,hbr⟩ := hQ r (Finset.mem_Ico.mp hr).1
    obtain ⟨hqt,hst,hdt,hbt⟩ := hQ t (Finset.mem_Ico.mp ht).1
    exact ladder_levels_distinct r t (Q r) hqr (by intro h; exact hsr (by simp [exceptionalPrimes,h])) hdr (by simpa [heq] using hdt)
  let f : ℕ→ℝ := fun p => if p ∈ exceptionalPrimes then 0 else Real.log (p:ℝ)
  have hsub : (Finset.Ico 1 k).image Q ⊆ (5^N-1).factorization.support := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hqr,hsr,hdr,hbr⟩ := hQ r (Finset.mem_Ico.mp hr).1
    apply hqr.mem_primeFactors
    · exact ladder_prime_divides_sequence r (Q r) N hqr
        (by intro h; exact hsr (by simp [exceptionalPrimes,h])) hdr
        (dvd_trans (pow_dvd_pow 2 (by have := (Finset.mem_Ico.mp hr).2; omega)) hd)
    · have : 1<5^N := one_lt_pow₀ (by decide) hN
      omega
  have hlower : (∑ r ∈ Finset.Ico 1 k, ((r+1:ℕ):ℝ)*Real.log 2) ≤
      ∑ r ∈ Finset.Ico 1 k, f (Q r) := by
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hqr,hsr,hdr,hbr⟩ := hQ r (Finset.mem_Ico.mp hr).1
    dsimp only [f]
    rw [if_neg hsr,←Real.log_pow]
    apply Real.log_le_log (pow_pos (by norm_num) _)
    exact_mod_cast (by omega : 2^(r+1) ≤ Q r)
  have hsum : (∑ r ∈ Finset.Ico 1 k, f (Q r)) ≤ radicalLog (5^N-1) := by
    rw [←Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    dsimp [f]
    split_ifs
    · exact le_rfl
    · apply Real.log_nonneg
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have he : 2*(∑ r ∈ Finset.Ico 1 k, ((r+1:ℕ):ℝ)*Real.log 2)=
      ((k:ℝ)*((k:ℝ)+1)-2)*Real.log 2 := by
    rw [←Finset.sum_mul,←mul_assoc,level_sum k (by omega)]
  rw [←he]
  linarith

/-- Weight two of the first sequence embeds its lower bound in the full ledger. -/
theorem weighted_radical_ladder (k N:ℕ) (hk:2≤k) (hN:N ≠ 0) (hd:2^k ∣ N) :
    ((k:ℝ)*((k:ℝ)+1)-2)*Real.log 2 ≤ weightedRadical N := by
  have hh := first_radical_ladder k N hk hN hd
  have h1 := radicalLog_nonneg (3*5^N+1)
  have h2 := radicalLog_nonneg (2*5^N+1)
  have h3 := radicalLog_nonneg (5*5^N+3)
  simpa [weightedRadical,fourWeights,fourForms,Fin.sum_univ_succ,add_assoc] using
    (show ((k:ℝ)*((k:ℝ)+1)-2)*Real.log 2 ≤
      2*radicalLog (5^N-1)+6*radicalLog (3*5^N+1)+
        radicalLog (2*5^N+1)+4*radicalLog (5*5^N+3) by linarith)
end ArithCoh.Parshin.MovingPrime
