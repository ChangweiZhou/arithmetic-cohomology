import RequestProject.Parshin.IterationThirtySeven.IntegralJ
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Actual integer coefficient and discriminant valuations for every prime
parameter p >= 5, not just the manuscript's numerical samples. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtySeven

theorem prime_not_dvd_two_three_powers {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) :
    ¬ p ∣ 2 ^ a * 3 ^ b := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · have h2 := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  · have h3 := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
    omega

theorem prime_parameter_unit {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ¬ (p : ℤ) ∣ (p : ℤ) - 1728 := by
  have hn : ¬ p ∣ 1728 := by
    exact prime_not_dvd_two_three_powers hp h5 6 3
  have hi : ¬ (p : ℤ) ∣ (1728 : ℤ) := by exact_mod_cast hn
  intro hd
  apply hi
  have h := dvd_sub (dvd_refl (p : ℤ)) hd
  simpa using h

theorem integer_padic_power {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) (n : ℕ) :
    padicValInt p (z ^ n) = n * padicValInt p z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero n hz) hz, ih]
    ring

theorem prime_parameter_valuations {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    padicValInt p (coefficientA (p : ℤ)) = 1 ∧
    padicValInt p (coefficientB (p : ℤ)) = 1 ∧
    padicValInt p (ellipticDiscriminant (p : ℤ)) = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hU := prime_parameter_unit hp h5
  have hU0 : (p : ℤ) - 1728 ≠ 0 := by
    intro h
    exact hU (by rw [h]; exact dvd_zero _)
  have h2 : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h3 : ¬ p ∣ 3 := by intro h; have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have hv2 : padicValInt p (-2) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    have : (p : ℤ) ∣ (2 : ℤ) := (dvd_neg.mp h)
    exact h2 (by exact_mod_cast this)
  have hv3 : padicValInt p (-3) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    have : (p : ℤ) ∣ (3 : ℤ) := (dvd_neg.mp h)
    exact h3 (by exact_mod_cast this)
  have hvc : padicValInt p (2985984 : ℤ) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    have hn : ¬ p ∣ 2985984 := by
      exact prime_not_dvd_two_three_powers hp h5 12 6
    exact_mod_cast hn
  have hvU : padicValInt p ((p : ℤ) - 1728) = 0 := padicValInt.eq_zero_of_not_dvd hU
  constructor
  · unfold coefficientA
    rw [padicValInt.mul (mul_ne_zero (by norm_num) hP) hU0,
      padicValInt.mul (by norm_num) hP, hv3, padicValInt_self, hvU]
  constructor
  · unfold coefficientB
    rw [padicValInt.mul (mul_ne_zero (by norm_num) hP) (pow_ne_zero 2 hU0),
      padicValInt.mul (by norm_num) hP, integer_padic_power hU0, hv2, padicValInt_self, hvU]
  · rw [ellipticDiscriminant_formula,
      padicValInt.mul (mul_ne_zero (by norm_num) (pow_ne_zero 2 hP)) (pow_ne_zero 3 hU0),
      padicValInt.mul (by norm_num) (pow_ne_zero 2 hP), integer_padic_power hP,
      integer_padic_power hU0, hvc, padicValInt_self, hvU]

end ArithCoh.Parshin.IterationThirtySeven
