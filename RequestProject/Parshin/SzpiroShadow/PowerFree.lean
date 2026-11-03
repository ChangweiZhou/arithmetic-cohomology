import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.SzpiroShadow

def primeRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors,p

/-- Genuine integer factorization bound, with all multiplicities bounded.
This does not assert density of the power-free parameter subfamily. -/
theorem bounded_multiplicity_radical (n B : ℕ) (hn : n≠0)
    (hB : ∀ p ∈ n.primeFactors,n.factorization p≤B) : n≤primeRadical n^B := by
  have hprod := Nat.factorization_prod_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  calc
    n = ∏ p ∈ n.primeFactors,p^n.factorization p := hprod.symm
    _ ≤ ∏ p ∈ n.primeFactors,p^B := by
      apply Finset.prod_le_prod
      · intro p hp;exact Nat.zero_le _
      · intro p hp
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hB p hp)
    _ = primeRadical n^B := by rw [Finset.prod_pow];rfl

theorem sixth_power_free_bound (n : ℕ) (hn : n≠0)
    (h : ∀ p ∈ n.primeFactors,n.factorization p≤5) : n≤primeRadical n^5 :=
  bounded_multiplicity_radical n 5 hn h

lemma no_common_fixed_divisor : Nat.gcd (256*1^3-27) (256*2^3-27)=1 := by norm_num
end ArithCoh.Parshin.SzpiroShadow
