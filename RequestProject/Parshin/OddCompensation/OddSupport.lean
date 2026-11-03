module
public import RequestProject.Parshin.OddCompensation.Arithmetic
public import Mathlib.Data.Nat.Prime.Int
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.OddCompensation

private theorem no_common_prime (u v p : ℕ) (hc : u.Coprime v) (hp : p.Prime)
    (hu : p ∣ u) (hv : p ∣ v) : False := by
  have hg := Nat.dvd_gcd hu hv
  rw [hc.gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

/-- Numerator primes cannot divide the primitive discriminant. -/
theorem numerator_disjoint_Q (u v p : ℕ) (hc : u.Coprime v) (hp : p.Prime)
    (hu : p ∣ u) : ¬ p ∣ (Q u v).natAbs := by
  intro hq
  have hqI : (p:ℤ) ∣ Q u v := Int.natCast_dvd.mpr hq
  have huI : (p:ℤ) ∣ (u:ℤ) := by exact_mod_cast hu
  have h4u : (p:ℤ) ∣ 4*(u:ℤ)^4 := dvd_mul_of_dvd_right (dvd_pow huI (by norm_num)) 4
  have hv4 : (p:ℤ) ∣ (v:ℤ)^4 := by
    convert dvd_sub h4u hqI using 1 <;> simp [Q]
  have hvI := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hv4
  have hv : p ∣ v := by exact_mod_cast hvI
  exact no_common_prime u v p hc hp hu hv

/-- Denominator primes are disjoint from Q away from 2. -/
theorem denominator_disjoint_Q (u v p : ℕ) (hc : u.Coprime v) (hp : p.Prime)
    (hp2 : p ≠ 2) (hv : p ∣ v) : ¬ p ∣ (Q u v).natAbs := by
  intro hq
  have hqI : (p:ℤ) ∣ Q u v := Int.natCast_dvd.mpr hq
  have hvI : (p:ℤ) ∣ (v:ℤ) := by exact_mod_cast hv
  have h4u : (p:ℤ) ∣ 4*(u:ℤ)^4 := by
    convert dvd_add hqI (dvd_pow hvI (by norm_num : 4 ≠ 0)) using 1 <;> simp [Q]
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h4u with h4 | hu4
  · have h4N : p ∣ 2^2 := by exact_mod_cast h4
    have h2 := hp.dvd_of_dvd_pow h4N
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · have huI := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hu4
    have hu : p ∣ u := by exact_mod_cast huI
    exact no_common_prime u v p hc hp hu hv

theorem discriminant_primes_are_units (u v p : ℕ) (hc : u.Coprime v)
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : p ∣ (Q u v).natAbs) :
    ¬ p ∣ u ∧ ¬ p ∣ v := by
  exact ⟨fun hu => numerator_disjoint_Q u v p hc hp hu hq,
    fun hv => denominator_disjoint_Q u v p hc hp hp2 hv hq⟩

end ArithCoh.Parshin.OddCompensation
