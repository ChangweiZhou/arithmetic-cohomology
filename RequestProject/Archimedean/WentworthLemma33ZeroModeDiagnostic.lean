module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: constant-mode compatibility matters

For initial boundary coefficients (c,x), consider the positive
semidefinite quadratic form induced by the 2×2 operator

  P(c,x) = (c+x,c+x).

Although ⟪Pf,f⟫=(c+x)²≥0, a *different* harmonic-mode model which
fixes the constant coefficient c while evolving only the positive
frequency with initial derivative (Pf)_1=c+x is not norm-expanding.

For f=(-2,1), the harmonic trace is (-2,exp(-t)), with strictly
smaller squared norm when t>0. Thus positivity of the FULL initial
quadratic form is insufficient if the constant-mode derivative is
silently set to zero while P still couples that mode.

This is a finite diagnostic of a modeling assumption, NOT a geometric
counterexample to Wentworth. The genuine exterior DtN kills constants
and preserves mean-zero inputs, which excludes this toy coupling.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

/-- Algebraic positivity of the full two-coordinate Green form. -/
theorem toyFullGreen_nonneg (c x : ℝ) :
    0 ≤ c * (c + x) + x * (c + x) := by
  nlinarith [sq_nonneg (c + x)]

/-- At f=(-2,1), the positive-mode normal derivative is -1, while
the constant mode is fixed by definition of the modeled harmonic flow. -/
theorem toyMixedHarmonic_eq_exp (t : ℝ) :
    Real.cosh t * (1 : ℝ) + Real.sinh t * (-1) =
      Real.exp (-t) := by
  simpa only [mul_one, mul_neg, mul_one, sub_eq_add_neg] using
    Real.cosh_sub_sinh t

/-- Even with a Green-positive full 2D form, the artificial
"constant fixed, positive mode coupled" evolution may contract.
This pinpoints why zero-mode compatibility is a real hypothesis
when upgrading Green positivity to Wentworth's sharp norm-one bound. -/
theorem toyFullGreen_not_enough_for_sharp_bound
    (t : ℝ) (ht : 0 < t) :
    ((-2 : ℝ)^2 +
      (Real.cosh t * 1 + Real.sinh t * (-1))^2) <
      ((-2 : ℝ)^2 + 1^2) := by
  rw [toyMixedHarmonic_eq_exp]
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have hlt : Real.exp (-t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-t) * (1 - Real.exp (-t)) :=
    mul_pos hpos (sub_pos.mpr hlt)
  nlinarith

end ArithCoh.Archimedean.WentworthLemma33

end
