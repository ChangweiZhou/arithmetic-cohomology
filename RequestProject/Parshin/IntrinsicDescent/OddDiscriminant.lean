import RequestProject.Parshin.AbsoluteBudgetCorestriction.NumberFieldTower
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.OddDiscriminant

def oddLog (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.erase 2, (n.factorization p:ℝ)*Real.log (p:ℝ)

theorem factor_log (n : ℕ) (hn : n ≠ 0) :
    Real.log (n:ℝ)=∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.log (p:ℝ) := by
  have hp := Nat.factorization_prod_pow_eq_self hn
  change (∏ p ∈ n.primeFactors, p^n.factorization p)=n at hp
  conv_lhs => rw [← hp]
  rw [Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,Real.log_pow]
  · intro p hmem
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hmem).ne_zero)

theorem oddLog_le_log (n : ℕ) (hn : n ≠ 0) : oddLog n ≤ Real.log (n:ℝ) := by
  rw [factor_log n hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 _)
    (fun p hp _ => mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))

def normalizedOdd (F : Type*) [Field F] [NumberField F] : ℝ :=
  oddLog (NumberField.discr F).natAbs/(Module.finrank ℚ F:ℝ)

theorem normalizedOdd_le_total (F : Type*) [Field F] [NumberField F] :
    normalizedOdd F ≤ ArithCoh.Parshin.AbsoluteBudgetCorestriction.Tower.normalizedDiscriminant F := by
  apply div_le_div_of_nonneg_right (oddLog_le_log _ (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)))
  positivity

/-- Primewise odd discriminant multiplicities scale with the field degree in
an extension unramified at odd primes. The supplied local unramifiedness law
is explicit; dyadic contributions are discarded rather than subtracted. -/
theorem transfer_primewise (support : Finset ℕ) (a b : ℕ → ℕ) (n m : ℝ)
    (hn : n ≠ 0) (hm : m ≠ 0)
    (hlocal : ∀ p ∈ support, (a p:ℝ)*m=(b p:ℝ)*n) :
    (∑ p ∈ support, (a p:ℝ)*Real.log (p:ℝ))/n=
      (∑ p ∈ support, (b p:ℝ)*Real.log (p:ℝ))/m := by
  apply (div_eq_div_iff hn hm).mpr
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  linear_combination Real.log (p:ℝ)*(hlocal p hp)

/-- Only the odd-part equality for F(i)/F is needed; no containment of a
chosen quadratic reconstruction field occurs in this transfer. -/
theorem intrinsic_transfer (F F' : Type*) [Field F] [Field F']
    [NumberField F] [NumberField F'] (cost : ℝ)
    (hcost : cost ≤ normalizedOdd F') (hodd : normalizedOdd F'=normalizedOdd F) :
    cost ≤ ArithCoh.Parshin.AbsoluteBudgetCorestriction.Tower.normalizedDiscriminant F :=
by
  rw [hodd] at hcost
  exact hcost.trans (normalizedOdd_le_total F)
end ArithCoh.Parshin.IntrinsicDescent.OddDiscriminant
