import RequestProject.Parshin.OrderStrataWieferich.Actual
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich
open scoped BigOperators
open CompactPlucker

lemma finite_factor_cost (N : ℕ) (hN : N ≠ 0) (s : Finset ℕ) :
    ( ∑ q ∈ s, (N.factorization q:ℝ)*Real.log (q:ℝ)) ≤ Real.log (N:ℝ) := by
  let t := s ∩ N.factorization.support
  have he : ( ∑ q ∈ s, (N.factorization q:ℝ)*Real.log (q:ℝ))=
       ∑ q ∈ t, (N.factorization q:ℝ)*Real.log (q:ℝ) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro q hq hn
    have hz : q∉N.factorization.support := fun hh => hn (Finset.mem_inter.mpr ⟨hq,hh⟩)
    rw [Finsupp.notMem_support_iff.mp hz]
    simp
  rw [he]
  exact index_cost_le N hN t Finset.inter_subset_right

lemma two_three_cost (N : ℕ) (hN : N ≠ 0) :
    (padicValNat 2 N:ℝ)*Real.log 2+(padicValNat 3 N:ℝ)*Real.log 3 ≤ Real.log (N:ℝ) := by
  have h := finite_factor_cost N hN {2,3}
  simp only [Finset.sum_insert (by decide : (2:ℕ)∉({3}:Finset ℕ)),Finset.sum_singleton] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [Nat.factorization_def _ Nat.prime_two,Nat.factorization_def _ (by decide : Nat.Prime 3)] at h
  exact h

lemma first_exceptional_bound (N : ℕ) (hN : N ≠ 0) :
    exceptionalCost (5^N-1) ≤ 2*Real.log 2+Real.log 3+Real.log (N:ℝ) := by
  have h5 := (FixedSExcess.exceptional_zeros N hN).1 0
  change padicValNat 5 (5^N-1)=0 at h5
  rw [FixedSExcess.exceptional_cost_fixed,FixedSExcess.two_lte N hN,
    FixedSExcess.three_lte N hN,h5]
  have hc := two_three_cost N hN
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  split_ifs <;> push_cast <;> nlinarith

lemma first_size_bound (N : ℕ) (hN : N ≠ 0) :
    (N:ℝ)*Real.log 5+2*Real.log 2-Real.log 5 ≤ Real.log ((5^N-1:ℕ):ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hp : 1 ≤ 5^k := Nat.one_le_pow _ _ (by decide)
  have hn : 4*5^k ≤ 5^(k+1)-1 := by rw [pow_succ]; omega
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(4*5^k:ℕ)) (show ((4*5^k:ℕ):ℝ) ≤ ((5^(k+1)-1:ℕ):ℝ) by exact_mod_cast hn)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hlog
  have h4 : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  norm_num only [Nat.cast_ofNat] at hlog
  rw [h4] at hlog
  push_cast
  linarith

/-- C: explicit one-factor bound, unconditional, with intrinsic excess unsolved. -/
theorem explicit_radical_bound (N : ℕ) (hN : N ≠ 0) :
    2*(N:ℝ)*Real.log 5-2*intrinsicExcess N-4*Real.log (N:ℝ)-2*Real.log 15 ≤ 
      weightedRadical N := by
  have hn : 5^N-1 ≠ 0 := by have := FixedSExcess.five_pow_ge N hN; omega
  have hsplit := factorization_split (5^N-1) hn
  rw [actual_excess_split N hN] at hsplit
  have hj := (actual_index_bound N hN).2
  have hs := first_exceptional_bound N hN
  have hz := first_size_bound N hN
  have hr := first_factor_le N
  have h15 : Real.log 15=Real.log 3+Real.log 5 := by
    rw [show (15:ℝ)=3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  rw [h15]
  linarith
end ArithCoh.Parshin.OrderStrataWieferich
