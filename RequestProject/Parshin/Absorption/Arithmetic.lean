module
public import RequestProject.Parshin.Absorption.Quotients
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Rat.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Absorption
open ArithCoh.Parshin.Horikawa

def T (m n : ℤ) := m^2+12*n^2
def D (m n : ℤ) := n*(m^2-4*n^2)
def numerator (m n : ℤ) := 16*(T m n)^3

theorem primitive_not_both_even {m n : ℤ} (hprim : Int.gcd m n = 1) :
    ¬ ((2:ℤ) ∣ m ∧ (2:ℤ) ∣ n) := by
  rintro ⟨hm,hn⟩
  have h := Int.dvd_coe_gcd hm hn
  rw [hprim] at h; norm_num at h

/-- Universal residue certificate. The finite enumeration is modulo a fixed
integer, so it covers every primitive pair, including negative numerators. -/
theorem numerator_core_not_divisible32 {m n : ℤ} (hprim : Int.gcd m n = 1) :
    ¬ (32:ℤ) ∣ T m n := by
  have hp := primitive_not_both_even hprim
  rw [Int.dvd_iff_emod_eq_zero] at *
  have hm : 0 ≤ m % 32 ∧ m % 32 < 32 := ⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩
  have hn : 0 ≤ n % 32 ∧ n % 32 < 32 := ⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩
  have hm2 : m % 2 = (m%32)%2 := by omega
  have hn2 : n % 2 = (n%32)%2 := by omega
  have he := ((Int.mod_modEq m 32).pow 2).add (((Int.mod_modEq n 32).pow 2).mul_left 12)
  change ((m%32)^2+12*(n%32)^2)%32 = T m n %32 at he
  rw [← he]
  obtain ⟨hml,hmu⟩ := hm
  obtain ⟨hnl,hnu⟩ := hn
  interval_cases hmr : m%32 <;> interval_cases hnr : n%32 <;>
    norm_num [hmr,hnr,hm2,hn2] at *

theorem numerator_valuation_bound {m n : ℤ} (hprim : Int.gcd m n = 1) :
    numerator m n ≠ 0 ∧ padicValInt 2 (numerator m n) ≤ 16 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnd := numerator_core_not_divisible32 hprim
  have hT : T m n ≠ 0 := by intro h; apply hnd; rw [h]; exact dvd_zero _
  have hv : padicValInt 2 (T m n) ≤ 4 := by
    have h := padicValInt_dvd_iff (p := 2) 5 (T m n)
    norm_num only [show (2:ℤ)^5 = 32 by norm_num] at h
    have hval : ¬ 5 ≤ padicValInt 2 (T m n) := fun hv => hnd (h.mpr (Or.inr hv))
    omega
  have hn : numerator m n ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hT)
  refine ⟨hn,?_⟩
  unfold numerator
  rw [padicValInt.mul (by norm_num) (pow_ne_zero _ hT),integer_power_order Nat.prime_two hT]
  have h16 : padicValInt 2 (16:ℤ) = 4 := by
    rw [show (16:ℤ) = 2^4 by norm_num,integer_power_order Nat.prime_two (by norm_num)]
    have h2 : padicValInt 2 (2:ℤ) = 1 := padicValInt.self (by norm_num : 1 < (2:ℕ))
    rw [h2]

  rw [h16]; omega

theorem odd_prime_no_common {m n : ℤ} (hprim : Int.gcd m n = 1)
    {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ¬ ((p:ℤ) ∣ numerator m n ∧ (p:ℤ) ∣ D m n) := by
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnot2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have hh : p ∣ 2 := by exact_mod_cast h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hnot16 : ¬ (p:ℤ) ∣ 16 := by
    intro h; apply hnot2; apply pp.dvd_of_dvd_pow (n := 4); norm_num; exact h
  have hcop : ¬ ((p:ℤ) ∣ m ∧ (p:ℤ) ∣ n) := by
    rintro ⟨hm,hn⟩
    have h := Int.dvd_coe_gcd hm hn
    rw [hprim] at h
    have hh : p ∣ 1 := by exact_mod_cast h
    exact hp.not_dvd_one hh
  have hTn : ¬ ((p:ℤ) ∣ T m n ∧ (p:ℤ) ∣ n) := by
    rintro ⟨hT,hn⟩
    have hnn : (p:ℤ) ∣ 12*n^2 := dvd_mul_of_dvd_right (dvd_pow hn (by norm_num : (2:ℕ) ≠ 0)) _
    have hmm : (p:ℤ) ∣ m^2 := by
      have hh := dvd_sub hT hnn; simpa [T] using hh
    exact hcop ⟨pp.dvd_of_dvd_pow hmm,hn⟩
  rintro ⟨hN,hD⟩
  have hT : (p:ℤ) ∣ T m n := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp hN).resolve_left hnot16)
  rcases pp.dvd_mul.mp hD with hn | hS
  · exact hTn ⟨hT,hn⟩
  · have hdiff : (p:ℤ) ∣ 16*n^2 := by
      have hh := dvd_sub hT hS
      convert hh using 1 <;> unfold T <;> ring
    have hn : (p:ℤ) ∣ n := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp hdiff).resolve_left hnot16)
    exact hTn ⟨hT,hn⟩

/-- Exact cancellation is supported at two, with a proved exponent bound. -/
theorem cancellation {m n : ℤ} (hprim : Int.gcd m n = 1) :
    ∃ c : ℕ, c ≤ 16 ∧ Int.gcd (numerator m n) ((D m n)^2) = 2^c := by
  let g := Int.gcd (numerator m n) ((D m n)^2)
  have hN := numerator_valuation_bound hprim
  have hg0 : g ≠ 0 := (Int.gcd_pos_of_ne_zero_left _ hN.1).ne'
  have hg : g = 2^g.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hg0 (by
    intro p hp hpg
    by_contra hodd
    have hpgZ : (p:ℤ) ∣ (g:ℤ) := by exact_mod_cast hpg
    have hNN : (p:ℤ) ∣ numerator m n := dvd_trans hpgZ (Int.gcd_dvd_left _ _)
    have hDD : (p:ℤ) ∣ (D m n)^2 := dvd_trans hpgZ (Int.gcd_dvd_right _ _)
    exact odd_prime_no_common hprim hp hodd ⟨hNN,(Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hDD⟩)
  refine ⟨g.primeFactorsList.length,?_,hg⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdiv : (2:ℤ)^g.primeFactorsList.length ∣ numerator m n := by
    have hh := Int.gcd_dvd_left (numerator m n) ((D m n)^2)
    change (g:ℤ) ∣ numerator m n at hh
    rw [hg] at hh; exact_mod_cast hh
  have he := (padicValInt_dvd_iff _ _).mp hdiv
  exact (he.resolve_left hN.1).trans hN.2

theorem rational_j {m n : ℤ} (hn : n ≠ 0) :
    j0 ((m:ℚ)/(n:ℚ)) = (numerator m n:ℚ)/(D m n:ℚ)^2 := by
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  unfold j0 numerator T D
  push_cast
  field_simp
  <;> ring
end ArithCoh.Parshin.Absorption
