import RequestProject.Parshin.CompactPlucker.RadicalExcess
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.MovingPrime
open CompactPlucker

def tripleX (N:ℕ) : Fin 4→ℕ := ![5^N-1,3*5^N,2*5^N,5^(N+1)]
def tripleY : Fin 4→ℕ := ![1,1,1,3]
def tripleZ (N:ℕ) : Fin 4→ℕ := ![5^N,3*5^N+1,2*5^N+1,5^(N+1)+3]

/-- Actual coprime additive triples for every positive exponent. -/
theorem primitive_triples (N:ℕ) (hN:N ≠ 0) (i:Fin 4) :
    0<tripleX N i ∧ 0<tripleY i ∧
    tripleX N i+tripleY i=tripleZ N i ∧
    Nat.Coprime (tripleX N i) (tripleY i) := by
  have h : 1<5^N := one_lt_pow₀ (by decide) hN
  have hp : 0<5^(N+1) := pow_pos (by decide) _
  fin_cases i <;> simp [tripleX,tripleY,tripleZ]
  · omega
  · decide

/-- Outside {2,3,5}, the abc radical support is exactly that of the original form. -/
theorem outside_support (N p:ℕ) (hN:N ≠ 0) (hp:p.Prime)
    (hs:p ∉ exceptionalPrimes) (i:Fin 4) :
    p ∣ tripleX N i*tripleY i*tripleZ N i ↔ p ∣ fourForms (5^N) i := by
  have h2 : p ≠ 2 := by intro h; subst p; exact hs (by simp [exceptionalPrimes])
  have h3 : p ≠ 3 := by intro h; subst p; exact hs (by simp [exceptionalPrimes])
  have h5 : p ≠ 5 := by intro h; subst p; exact hs (by simp [exceptionalPrimes])
  have hd2 : ¬p ∣ 2 := by intro hd; exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hd3 : ¬p ∣ 3 := by intro hd; exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  have hd5 : ¬p ∣ 5 := by intro hd; exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
  have hpow : ∀ n:ℕ, ¬p ∣ 5^n := fun n hd => hd5 (hp.dvd_of_dvd_pow hd)
  fin_cases i <;> simp [tripleX,tripleY,tripleZ,fourForms,pow_succ,
    hp.dvd_mul,hpow,hd2,hd3,hd5,hp.not_dvd_one,mul_comm]
end ArithCoh.Parshin.MovingPrime
