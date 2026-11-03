import RequestProject.Parshin.OrderStrataWieferich.Orders
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich
open scoped BigOperators

/-- Finite weighted excess decomposition, generalized to any period ledger. -/
theorem excess_split (s : Finset ℕ) (v intrinsic lift : ℕ → ℕ)
    (hpos :  ∀ q ∈ s, 1 ≤ intrinsic q)
    (hval :  ∀ q ∈ s, v q=intrinsic q+lift q) :
    ( ∑ q ∈ s, ((v q-1:ℕ):ℝ)*Real.log (q:ℝ))=
      ( ∑ q ∈ s, ((intrinsic q-1:ℕ):ℝ)*Real.log (q:ℝ))+
       ∑ q ∈ s, (lift q:ℝ)*Real.log (q:ℝ) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have he : intrinsic q+lift q-1=(intrinsic q-1)+lift q := by have := hpos q hq; omega
  rw [hval q hq,he,Nat.cast_add]
  ring

/-- Index lifting over any subset of prime divisors costs at most log N. -/
theorem index_cost_le (N : ℕ) (hN : N ≠ 0) (s : Finset ℕ)
    (hs : s  ⊆  N.factorization.support) :
    ( ∑ q ∈ s, (N.factorization q:ℝ)*Real.log (q:ℝ)) ≤ Real.log (N:ℝ) := by
  rw [IterationForty.log_nat_factorization hN]
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro q hq _
  have hp : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hq)
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

/-- The sharp acceptance criterion is conditional on an independent Wieferich
saving; no proportional saving is supplied by this theorem. -/
theorem saving_to_radical (N R W : ℝ) (eps C : ℝ)
    (hcost : 2*N*Real.log 5-2*W-4*Real.log N-2*Real.log 15 ≤ R)
    (hsave : W ≤ (1-eps)*N*Real.log 5+C) :
    2*eps*N*Real.log 5-4*Real.log N-2*Real.log 15-2*C ≤ R := by
  nlinarith

/-- Small radical forces large intrinsic excess, with all lower order terms kept. -/
theorem necessary_excess (N R W : ℝ)
    (hcost : 2*N*Real.log 5-2*W-4*Real.log N-2*Real.log 15 ≤ R) :
    N*Real.log 5-R/2-2*Real.log N-Real.log 15 ≤ W := by
  linarith
end ArithCoh.Parshin.OrderStrataWieferich
