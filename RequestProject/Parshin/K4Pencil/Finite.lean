module
public import RequestProject.Parshin.K4Pencil.Congruence
public import Mathlib.Data.Nat.Factorization.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.K4Pencil

theorem D_int_cast (n : ℤ) : ((D n : ℤ) : ℝ) = D (n:ℝ) := by simp [D]

def finiteSupport (S : Finset ℕ) (n : ℤ) := (D n).natAbs.primeFactors ∪ S

theorem log_factorization_sum {S : Finset ℕ} {n : ℤ}
    (hS : ∀ p ∈ S, p.Prime) :
    Real.log ((D n).natAbs:ℝ) =
      ∑ p ∈ finiteSupport S n, (padicValInt p (D n):ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  have ht : (D n).natAbs.factorization.support ⊆ finiteSupport S n := by
    simp [finiteSupport]
  rw [Finset.sum_subset ht]
  · apply Finset.sum_congr rfl
    intro p hp
    have hprime : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h
      · exact Nat.prime_of_mem_primeFactors h
      · exact hS p h
    rw [Nat.factorization_def _ hprime]
    rfl
  · intro p hp hnot
    simp only [Finsupp.notMem_support_iff.mp hnot, Nat.cast_zero,zero_mul]

/-- The local input is the usual node-thickness lower bound away from S.
The global input is domination of a finite sum of local contributions. -/
theorem finite_budget {S : Finset ℕ} {n : ℤ} {Δ : ℝ} {localMass : ℕ → ℝ}
    (hS : ∀ p ∈ S, p.Prime)
    (hlocal : ∀ p ∈ finiteSupport S n \ S,
      (padicValInt p (D n):ℝ)*Real.log p ≤ localMass p)
    (hglobal : (∑ p ∈ finiteSupport S n \ S, localMass p) ≤ Δ) :
    Real.log ((D n).natAbs:ℝ)-exceptionalCost S n ≤ Δ := by
  have hsum := Finset.sum_le_sum hlocal
  have hsub : S ⊆ finiteSupport S n := by simp [finiteSupport]
  rw [Finset.sum_sdiff_eq_sub hsub, ← log_factorization_sum hS] at hsum
  exact hsum.trans hglobal

theorem discriminant_growth {S : Finset ℕ} {n : ℤ} {Δ : ℝ} {localMass : ℕ → ℝ}
    (hn : 1024 ≤ n) (hS : ∀ p ∈ S, p.Prime)
    (hlocal : ∀ p ∈ finiteSupport S n \ S,
      (padicValInt p (D n):ℝ)*Real.log p ≤ localMass p)
    (hglobal : (∑ p ∈ finiteSupport S n \ S, localMass p) ≤ Δ) :
    21*Real.log (n:ℝ)+Real.log 10-exceptionalCost S n ≤ Δ := by
  have hnR : (1024:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℤ) < D n := by
    have := D_positive hnR
    rw [← D_int_cast] at this
    exact_mod_cast this
  have ha : ((D n).natAbs:ℝ) = D (n:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by exact_mod_cast hp),D_int_cast]
  have h := finite_budget hS hlocal hglobal
  rw [ha] at h
  linarith [log_D_growth hnR]
end ArithCoh.Parshin.K4Pencil
