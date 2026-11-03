import RequestProject.Parshin.OrderStrataWieferich.Ledger
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich
open scoped BigOperators
open CompactPlucker

def movingSupport (N : ℕ) : Finset ℕ := (5^N-1).factorization.support.filter
  (fun q => q ∉ exceptionalPrimes)
def intrinsicExcess (N : ℕ) : ℝ :=  ∑ q ∈ movingSupport N,
  ((padicValNat q (5^(orderOf (5:ZMod q))-1)-1:ℕ):ℝ)*Real.log (q:ℝ)
def indexExcess (N : ℕ) : ℝ :=  ∑ q ∈ movingSupport N,
  ((padicValNat q N):ℝ)*Real.log (q:ℝ)

lemma support_data (N q : ℕ) (hN : N ≠ 0) (hq : q ∈ movingSupport N) :
    q.Prime  ∧  Odd q  ∧  ¬q  ∣  5  ∧  q  ∣  5^N-1 := by
  obtain ⟨hmem,hs⟩ := Finset.mem_filter.mp hq
  have hp : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hmem)
  have hd := (Nat.mem_primeFactors.mp (show q ∈ (5^N-1).primeFactors from hmem)).2.1
  have h2 : q ≠ 2 := by intro hh; subst q; exact hs (by simp [exceptionalPrimes])
  have h5 : q ≠ 5 := by intro hh; subst q; exact hs (by simp [exceptionalPrimes])
  exact ⟨hp,hp.odd_of_ne_two h2,fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h),hd⟩

/-- B1 for the actual first sequence and its actual multiplicative orders. -/
theorem actual_excess_split (N : ℕ) (hN : N ≠ 0) :
    repeatedExcess (5^N-1)=intrinsicExcess N+indexExcess N := by
  have hfilter : repeatedExcess (5^N-1)=
       ∑ q ∈ movingSupport N, (((5^N-1).factorization q-1:ℕ):ℝ)*Real.log (q:ℝ) := by
    unfold repeatedExcess movingSupport
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> rfl
  rw [hfilter]
  apply excess_split
  · intro q hq
    obtain ⟨hp,ho,h5,hdiv⟩ := support_data N q hN hq
    letI : Fact q.Prime := ⟨hp⟩
    have hv := order_lte q N hp ho h5 hN hdiv
    have hn : 5^N-1 ≠ 0 := by have := FixedSExcess.five_pow_ge N hN; omega
    have he : 1 ≤ padicValNat q (5^N-1) := by
      apply (padicValNat_dvd_iff_le hn).mp
      simpa using hdiv
    have hd := (order_periods q N hp h5 hdiv).1
    have hd0 : orderOf (5:ZMod q) ≠ 0 := by intro hh; rw [hh] at hd; exact hN (by simpa using hd)
    have hn0 : 5^(orderOf (5:ZMod q))-1 ≠ 0 := by
      have := FixedSExcess.five_pow_ge _ hd0; omega
    have hper : q  ∣  5^(orderOf (5:ZMod q))-1 := by
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      rw [Nat.cast_sub (Nat.one_le_pow _ 5 (by decide)),Nat.cast_pow,Nat.cast_one]
      exact sub_eq_zero.mpr (pow_orderOf_eq_one (5:ZMod q))
    apply (padicValNat_dvd_iff_le hn0).mp
    simpa using hper
  · intro q hq
    obtain ⟨hp,ho,h5,hdiv⟩ := support_data N q hN hq
    rw [Nat.factorization_def _ hp]
    exact order_lte q N hp ho h5 hN hdiv

/-- All three radical contributions ignored here are nonnegative. -/
theorem first_factor_le (N : ℕ) : 2*radicalLog (5^N-1) ≤ weightedRadical N := by
  have hr (n : ℕ) : 0 ≤ radicalLog n := by
    apply Finset.sum_nonneg
    intro q hq
    split_ifs
    · exact le_rfl
    · have hp := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors from hq)
      exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  unfold weightedRadical
  simp only [Fin.sum_univ_succ,fourWeights,fourForms,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,add_zero]
  have := hr (3*5^N+1)
  have := hr (2*5^N+1)
  have := hr (5*5^N+3)
  nlinarith
/-- B2 for the actual support, including the case q does not divide N. -/
theorem actual_index_bound (N : ℕ) (hN : N ≠ 0) :
    0 ≤ indexExcess N  ∧  indexExcess N ≤ Real.log (N:ℝ) := by
  have heq : indexExcess N= ∑ q ∈ movingSupport N,
      (N.factorization q:ℝ)*Real.log (q:ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Nat.factorization_def _ (support_data N q hN hq).1]
  rw [heq]
  constructor
  · apply Finset.sum_nonneg
    intro q hq
    have hp := (support_data N q hN hq).1
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  · let t := movingSupport N ∩ N.factorization.support
    have hsum : ( ∑ q ∈ movingSupport N, (N.factorization q:ℝ)*Real.log (q:ℝ))=
         ∑ q ∈ t, (N.factorization q:ℝ)*Real.log (q:ℝ) := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro q hq hnot
      have hn : q∉N.factorization.support := by
        intro hh
        exact hnot (Finset.mem_inter.mpr ⟨hq,hh⟩)
      rw [Finsupp.notMem_support_iff.mp hn]
      simp
    rw [hsum]
    exact index_cost_le N hN t Finset.inter_subset_right
end ArithCoh.Parshin.OrderStrataWieferich
