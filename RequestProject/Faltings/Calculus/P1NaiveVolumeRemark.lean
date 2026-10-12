import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Faltings 1984, p.406: the P¹ counterexample to naive covolume RR

Immediately AFTER Theorem 3 Faltings gives, for the originally proposed
Arakelov volume on O(n·∞) over a totally complex number field,

  volume(n) = ( (n!)^n (n+1)
                / ((2π)^(n+1) ∏_{i=0}^{n-1}(i!)²) ) ^ ([K:ℚ]/2).

He observes that its LOGARITHM is not a quadratic polynomial in n.

This module isolates a finite, exact obstruction: the factorial quotient
without (2π)^(n+1) is 2, 12, 216, 11520 at n=1,2,3,4,
and its multiplicative third difference is 80/81, not 1.
The (2π)^(n+1) contribution is affine after taking logarithms, and the
positive field-degree exponent cannot change nonquadraticity.

We prove this consequence of the PRINTED formula.  This file does NOT
construct the original Arakelov Haar/convex-body volume and does not
assert that the printed formula itself has been geometrically derived.
It is kept out of the accepted Faltings root until focused Lean checking.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The factorial quotient inside Faltings's printed P¹ expression,
excluding its (2π)^(n+1) denominator. -/
def p1NaiveFactor (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ)^n * (n + 1 : ℝ)) /
    (∏ i ∈ Finset.range n, (Nat.factorial i : ℝ)^2)

/-- The first four arithmetic evaluations, with no analytic assumptions. -/
theorem p1NaiveFactor_one : p1NaiveFactor 1 = 2 := by
  norm_num [p1NaiveFactor, Finset.prod_range_succ, Nat.factorial]

theorem p1NaiveFactor_two : p1NaiveFactor 2 = 12 := by
  norm_num [p1NaiveFactor, Finset.prod_range_succ, Nat.factorial]

theorem p1NaiveFactor_three : p1NaiveFactor 3 = 216 := by
  norm_num [p1NaiveFactor, Finset.prod_range_succ, Nat.factorial]

theorem p1NaiveFactor_four : p1NaiveFactor 4 = 11520 := by
  norm_num [p1NaiveFactor, Finset.prod_range_succ, Nat.factorial]

/-- The exact third multiplicative difference is 80/81 rather than 1. -/
theorem p1NaiveFactor_cubic_ratio :
    (p1NaiveFactor 4 * p1NaiveFactor 2^3) /
      (p1NaiveFactor 3^3 * p1NaiveFactor 1) = (80 : ℝ) / 81 := by
  rw [p1NaiveFactor_four, p1NaiveFactor_two,
    p1NaiveFactor_three, p1NaiveFactor_one]
  norm_num

private theorem exp_three_log (x : ℝ) (hx : 0 < x) :
    Real.exp (3 * Real.log x) = x^3 := by
  have h : (3 : ℝ) * Real.log x =
      (Real.log x + Real.log x) + Real.log x := by ring
  rw [h, Real.exp_add, Real.exp_add, Real.exp_log hx]
  ring

/-- Any real quadratic logarithm at n=1,2,3,4 forces the third
multiplicative difference to be 1.  This is a general four-point
test, proved using exp/log identities rather than an asymptotic claim. -/
private theorem log_four_values_force_cubic_ratio
    (x₁ x₂ x₃ x₄ : ℝ)
    (h₁ : 0 < x₁) (h₂ : 0 < x₂)
    (h₃ : 0 < x₃) (h₄ : 0 < x₄)
    (a b c : ℝ)
    (e₁ : Real.log x₁ = a + b + c)
    (e₂ : Real.log x₂ = 4*a + 2*b + c)
    (e₃ : Real.log x₃ = 9*a + 3*b + c)
    (e₄ : Real.log x₄ = 16*a + 4*b + c) :
    x₄ * x₂^3 = x₃^3 * x₁ := by
  have hLog : Real.log x₄ + 3 * Real.log x₂ =
      3 * Real.log x₃ + Real.log x₁ := by
    linarith [e₁, e₂, e₃, e₄]
  have hExp := congrArg Real.exp hLog
  rw [Real.exp_add, Real.exp_add,
    Real.exp_log h₄, Real.exp_log h₁,
    exp_three_log x₂ h₂, exp_three_log x₃ h₃] at hExp
  exact hExp

/-- The source's nonquadraticity, with the exponent [K:ℚ]/2 represented
by a NONZERO real m and log(2π) represented by a real C.
The positivity of the original exponent follows from the field degree.

The four equations are the printed factorial formula evaluated at
n=1,2,3,4, AFTER taking the logarithm:
  m (log A_n - (n+1) C).
The result is independent of C: the linear log(2π) term cancels. -/
theorem p1_naive_four_sample_log_nonquadratic
    (m C : ℝ) (hm : m ≠ 0) :
    ¬ ∃ a b c : ℝ,
      m * (Real.log 2 - 2*C) = a + b + c ∧
      m * (Real.log 12 - 3*C) = 4*a + 2*b + c ∧
      m * (Real.log 216 - 4*C) = 9*a + 3*b + c ∧
      m * (Real.log 11520 - 5*C) = 16*a + 4*b + c := by
  rintro ⟨a, b, c, e₁, e₂, e₃, e₄⟩
  have hZero : m * (Real.log 11520 +
        3 * Real.log 12 - 3 * Real.log 216 - Real.log 2) = 0 := by
    linear_combination e₄ - 3*e₃ + 3*e₂ - e₁
  have hDiff :
      Real.log 11520 + 3 * Real.log 12 -
        3 * Real.log 216 - Real.log 2 = 0 :=
    (mul_eq_zero.mp hZero).resolve_left hm
  have hLog : Real.log (11520 : ℝ) + 3 * Real.log 12 =
      3 * Real.log 216 + Real.log 2 := by
    linarith
  have hExp := congrArg Real.exp hLog
  rw [Real.exp_add, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 11520),
    Real.exp_log (by norm_num : (0 : ℝ) < 2),
    exp_three_log 12 (by norm_num),
    exp_three_log 216 (by norm_num)] at hExp
  have hNotEqual : (11520 : ℝ) * 12^3 ≠ 216^3 * 2 := by norm_num
  exact hNotEqual hExp

end ArithCoh.Faltings.Calculus
