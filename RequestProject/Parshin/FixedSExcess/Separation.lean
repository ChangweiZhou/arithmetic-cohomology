import RequestProject.Parshin.CompactPlucker.RadicalExcess
import Mathlib.NumberTheory.Multiplicity

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FixedSExcess

def coefficients : Fin 4→ℤ := ![1,3,2,5]
def constants : Fin 4→ℤ := ![-1,1,1,3]
def linearForm (i : Fin 4) (x : ℤ) := coefficients i*x+constants i
def resultant (i j : Fin 4) := coefficients j*constants i-coefficients i*constants j

theorem six_resultants :
    resultant 0 1 = -4 ∧ resultant 0 2 = -3 ∧ resultant 0 3 = -8 ∧
    resultant 1 2 = -1 ∧ resultant 1 3 = -4 ∧ resultant 2 3 = -1 := by
  norm_num [resultant,coefficients,constants,Matrix.cons_val_three,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

/-- A Bezout identity in the actual integer parameter, not a supplied resultant ledger. -/
theorem linear_bezout (i j : Fin 4) (x : ℤ) :
    coefficients j*linearForm i x-coefficients i*linearForm j x=resultant i j := by
  unfold linearForm resultant
  ring

theorem common_divisor_resultant (q : ℕ) (i j : Fin 4) (x : ℤ)
    (hi : (q:ℤ) ∣ linearForm i x) (hj : (q:ℤ) ∣ linearForm j x) :
    (q:ℤ) ∣ resultant i j := by
  rw [←linear_bezout i j x]
  exact dvd_sub (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hj _)

/-- Uniform separation at every moving prime, not just the factored samples. -/
theorem moving_prime_separation (q : ℕ) (hq : q.Prime) (h7 : 7≤q)
    (i j : Fin 4) (hij : i ≠ j) (x : ℤ) :
    ¬ ((q:ℤ) ∣ linearForm i x ∧ (q:ℤ) ∣ linearForm j x) := by
  have h2 : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : ¬q ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h4 : ¬q ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h1 : ¬q ∣ 1 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h8 : ¬q ∣ 8 := by
    intro h
    exact h2 (hq.dvd_of_dvd_pow (show q ∣ 2^3 by simpa using h))
  intro ⟨hi,hj⟩
  have hd := common_divisor_resultant q i j x hi hj
  fin_cases i <;> fin_cases j
  all_goals try norm_num [resultant,coefficients,constants,Matrix.cons_val_three,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at hij hd
  all_goals try norm_cast at hd
  all_goals contradiction

end ArithCoh.Parshin.FixedSExcess
