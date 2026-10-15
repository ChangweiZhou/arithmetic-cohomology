import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic

/-!
# Faltings 1984, Theorem 4(c): quadratic coefficient extraction

A quadratic polynomial bounded in absolute value by a linear function
on all natural numbers has zero quadratic coefficient.  No limit theorem
or unjustified coefficient-comparison meta-rule is used.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

/-- A quadratic polynomial bounded above by a linear function on all
naturals has nonpositive quadratic coefficient. -/
theorem quadraticCoeff_nonpos_of_linear_upper
    (a b c C : ℝ)
    (hUpper : ∀ n : ℕ,
      a * (n : ℝ)^2 + b * (n : ℝ) + c ≤ C * ((n : ℝ) + 1)) :
    a ≤ 0 := by
  by_contra hNot
  have ha : 0 < a := lt_of_not_ge hNot
  let T : ℝ := |b| + |c| + |C| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * T / a + 2)
  have hDivNonneg : 0 ≤ 2 * T / a :=
    div_nonneg (le_of_lt (by positivity : 0 < 2 * T)) (le_of_lt ha)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have haN : 2 * T < a * (n : ℝ) := by
    have hd : 2 * T / a < (n : ℝ) := by linarith
    calc
      2 * T < (n : ℝ) * a := (div_lt_iff₀ ha).mp hd
      _ = a * (n : ℝ) := mul_comm _ _
  have haNsq : 2 * T * (n : ℝ) < a * (n : ℝ)^2 := by
    have hh := mul_lt_mul_of_pos_right haN hnpos
    nlinarith
  have hb : -|b| * (n : ℝ) ≤ b * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (neg_abs_le b) (le_of_lt hnpos)
  have hc : -|c| * (n : ℝ) ≤ c := by
    have ht : 0 ≤ |c| * ((n : ℝ) - 1) :=
      mul_nonneg (abs_nonneg c) (by linarith)
    nlinarith [neg_abs_le c]
  have hC : C * ((n : ℝ) + 1) ≤ 2 * |C| * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (le_abs_self C) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
    have h2 : 0 ≤ |C| * ((n : ℝ) - 1) :=
      mul_nonneg (abs_nonneg C) (by linarith)
    nlinarith
  have hRemainderPos : 0 < (|b| + |c| + 2) * (n : ℝ) :=
    mul_pos (by positivity) hnpos
  have hBoundN := hUpper n
  dsimp [T] at haNsq
  nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg C]

/-- Two-sided version: absolute linear bound forces zero quadratic
coefficient. -/
theorem quadraticCoeff_zero_of_linear_abs_bound
    (a b c C : ℝ)
    (hBound : ∀ n : ℕ,
      |a * (n : ℝ)^2 + b * (n : ℝ) + c| ≤
        C * ((n : ℝ) + 1)) :
    a = 0 := by
  have hUpper (n : ℕ) :
      a * (n : ℝ)^2 + b * (n : ℝ) + c ≤
        C * ((n : ℝ) + 1) :=
    (abs_le.mp (hBound n)).2
  have hLower (n : ℕ) :
      (-a) * (n : ℝ)^2 + (-b) * (n : ℝ) + (-c) ≤
        C * ((n : ℝ) + 1) := by
    have hh := (abs_le.mp (hBound n)).1
    nlinarith
  have h1 := quadraticCoeff_nonpos_of_linear_upper a b c C hUpper
  have h2 := quadraticCoeff_nonpos_of_linear_upper (-a) (-b) (-c) C hLower
  linarith

end ArithCoh.Faltings
