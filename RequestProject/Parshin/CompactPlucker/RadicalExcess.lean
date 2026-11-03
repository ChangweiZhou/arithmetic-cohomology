import RequestProject.Parshin.IterationForty.IntegralDiscriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CompactPlucker
open scoped BigOperators

def exceptionalPrimes : Finset ℕ := {2,3,5}
def radicalLog (n : ℕ) : ℝ := ∑ p ∈ n.factorization.support,
  if p ∈ exceptionalPrimes then 0 else Real.log (p:ℝ)
def repeatedExcess (n : ℕ) : ℝ := ∑ p ∈ n.factorization.support,
  if p ∈ exceptionalPrimes then 0 else ((n.factorization p-1:ℕ):ℝ)*Real.log (p:ℝ)
def exceptionalCost (n : ℕ) : ℝ := ∑ p ∈ n.factorization.support,
  if p ∈ exceptionalPrimes then (n.factorization p:ℝ)*Real.log (p:ℝ) else 0

/-- Actual prime factorization produces the exact decomposition; no log-product
or valuation ledger is supplied as a hypothesis. -/
theorem factorization_split (n : ℕ) (hn : n ≠ 0) :
    Real.log (n:ℝ)=radicalLog n+repeatedExcess n+exceptionalCost n := by
  rw [IterationForty.log_nat_factorization hn]
  unfold radicalLog repeatedExcess exceptionalCost
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hk : 1≤n.factorization p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  by_cases hs : p ∈ exceptionalPrimes
  · simp [hs]
  · simp [hs,Nat.cast_sub hk]
    ring

def fourForms (x : ℕ) : Fin 4→ℕ := ![x-1,3*x+1,2*x+1,5*x+3]
def fourWeights : Fin 4→ℝ := ![2,6,1,4]
def weightedLogSize (N : ℕ) : ℝ := ∑ i : Fin 4, fourWeights i*Real.log (fourForms (5^N) i:ℝ)
def weightedRadical (N : ℕ) : ℝ := ∑ i : Fin 4, fourWeights i*radicalLog (fourForms (5^N) i)
def weightedExcess (N : ℕ) : ℝ := ∑ i : Fin 4, fourWeights i*repeatedExcess (fourForms (5^N) i)
def weightedExceptional (N : ℕ) : ℝ := ∑ i : Fin 4, fourWeights i*exceptionalCost (fourForms (5^N) i)

lemma forms_nonzero (N : ℕ) (hN : N ≠ 0) (i : Fin 4) : fourForms (5^N) i ≠ 0 := by
  have hx : 2≤5^N := by
    cases N with
    | zero => contradiction
    | succ n =>
      have h : 0<5^n := pow_pos (by decide) n
      rw [pow_succ]
      omega
  fin_cases i <;> simp [fourForms] <;> omega

/-- Exact weighted radical identity for every N>0, rather than the seven samples. -/
theorem weighted_factorization_split (N : ℕ) (hN : N ≠ 0) :
    weightedRadical N=weightedLogSize N-weightedExcess N-weightedExceptional N := by
  have h : weightedLogSize N=weightedRadical N+weightedExcess N+weightedExceptional N := by
    unfold weightedLogSize weightedRadical weightedExcess weightedExceptional
    simp_rw [factorization_split _ (forms_nonzero N hN _),mul_add]
    simp only [Finset.sum_add_distrib]
  linarith

/-- The sought radical lower bound is exactly an upper bound on both excesses.
This equivalence does not assume or produce that missing number-theoretic estimate. -/
theorem radical_lower_iff (N : ℕ) (hN : N ≠ 0) (c : ℝ) :
    c≤weightedRadical N ↔ weightedExcess N+weightedExceptional N≤weightedLogSize N-c := by
  rw [weighted_factorization_split N hN]
  constructor <;> intro h <;> linarith

lemma repeated_prime_counterexamples :
    7^2 ∣ fourForms (5^7) 3 ∧ 19^2 ∣ fourForms (5^14) 2 ∧
      7 ∉ exceptionalPrimes ∧ 19 ∉ exceptionalPrimes := by
  norm_num [fourForms,exceptionalPrimes,Matrix.cons_val_three,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail]
end ArithCoh.Parshin.CompactPlucker
