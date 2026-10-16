import RequestProject.Parshin.AbsoluteBudgetCorestriction.CertifiedSupport
import Mathlib.Data.Nat.Factorization.Basic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Excess
variable {P : Type*}
def mass (s : Finset P) (e : P → ℕ) (w : P → ℝ) : ℝ := ∑ p ∈ s, (e p:ℝ)*w p
def excess (s : Finset P) (e : P → ℕ) (w : P → ℝ) : ℝ :=
  ∑ p ∈ s, ((e p:ℝ)-1+(if e p % 3=0 then 1 else 0))*w p
def active (s : Finset P) (e : P → ℕ) (w : P → ℝ) : ℝ :=
  ∑ p ∈ s, if e p % 3=0 then 0 else w p

theorem exact_ledger (s : Finset P) (e : P → ℕ) (w : P → ℝ) :
    mass s e w=excess s e w+active s e w := by
  unfold mass excess active
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> ring

theorem excess_nonnegative (s : Finset P) (e : P → ℕ) (w : P → ℝ)
    (he : ∀ p ∈ s, 1 ≤ e p) (hw : ∀ p ∈ s, 0 ≤ w p) :
    0 ≤ excess s e w := by
  apply Finset.sum_nonneg
  intro p hp
  have hh : (1:ℝ) ≤ e p := by exact_mod_cast he p hp
  apply mul_nonneg _ (hw p hp)
  split_ifs <;> linarith

/-- Rewriting exponents as excess multiplicity gives the same truncated
support cost. It is exact algebra, and supplies no upper bound on excess. -/
theorem tame_cost (s : Finset P) (e : P → ℕ) (w : P → ℝ) (d sigma : ℝ)
    (hd : (2/3)*active s e w+sigma ≤ d) :
    2*mass s e w-2*excess s e w+3*sigma ≤ 3*d := by
  rw [exact_ledger]
  linarith

theorem stream_field_cost (s : Finset P) (e : P → ℕ) (w : P → ℝ)
    (d H ell sigma fixedError : ℝ)
    (hsize : mass s e w=2*H-ell/2)
    (hd : (2/3)*active s e w+sigma*H-fixedError/3 ≤ d) :
    4*H-ell-2*excess s e w+3*sigma*H-fixedError ≤ 3*d := by
  have hh := tame_cost s e w d (sigma*H-fixedError/3) (by linarith)
  rw [hsize] at hh
  linarith

def actual (n : ℕ) : ℝ := excess n.primeFactors n.factorization (fun p => Real.log (p:ℝ))
def actualActive (n : ℕ) : ℝ := active n.primeFactors n.factorization (fun p => Real.log (p:ℝ))

theorem log_factorization (n : ℕ) (hn : n ≠ 0) :
    Real.log (n:ℝ)=mass n.primeFactors n.factorization (fun p => Real.log (p:ℝ)) := by
  have hprod : n=∏ p ∈ n.primeFactors,p^(n.factorization p) := by
    exact (Nat.factorization_prod_pow_eq_self hn).symm
  nth_rw 1 [hprod]
  rw [Nat.cast_prod,Real.log_prod]
  · unfold mass
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_pow,Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem actual_exact (n : ℕ) (hn : n ≠ 0) :
    Real.log (n:ℝ)=actual n+actualActive n := by
  rw [log_factorization n hn,exact_ledger]
  rfl
end ArithCoh.Parshin.SwitchLineThickness.Excess
