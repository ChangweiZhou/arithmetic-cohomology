import RequestProject.Parshin.IterationThirtySeven.IntegralJ
import Mathlib.Tactic.ComputeDegree

/-! Exact Legendre numerator, denominator and degree-six parameter equation.
The factors witness the two finite quadratic cusps, while degree difference
two records the pole at infinity; moduli descent is not asserted. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtySeven
open Polynomial

def legendreNumerator : Polynomial ℚ := C 256 * (1 - X + X ^ 2) ^ 3
def legendreDenominator : Polynomial ℚ := X ^ 2 * (1 - X) ^ 2
def legendreParameterEquation (j : ℚ) : Polynomial ℚ :=
  legendreNumerator - C j * legendreDenominator

theorem legendreNumerator_degree : legendreNumerator.natDegree = 6 := by
  unfold legendreNumerator
  compute_degree!

theorem legendreDenominator_degree : legendreDenominator.natDegree = 4 := by
  unfold legendreDenominator
  compute_degree!

theorem legendreParameterEquation_degree (j : ℚ) :
    (legendreParameterEquation j).natDegree = 6 := by
  unfold legendreParameterEquation legendreNumerator legendreDenominator
  compute_degree!

theorem legendre_finite_cusp_units :
    legendreNumerator.eval 0 = 256 ∧ legendreNumerator.eval 1 = 256 ∧
    ((1 - X : Polynomial ℚ) ^ 2).eval 0 = 1 ∧ ((X : Polynomial ℚ) ^ 2).eval 1 = 1 := by
  norm_num [legendreNumerator]

theorem legendre_denominator_factors :
    legendreDenominator = X ^ 2 * (X - 1) ^ 2 := by
  unfold legendreDenominator
  ring

theorem legendre_polynomial_equation (j l : ℚ) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    (legendreParameterEquation j).eval l = 0 ↔ legendreJ l = j := by
  have hd : l ^ 2 * (1 - l) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h1)))
  simp only [legendreParameterEquation, legendreNumerator, legendreDenominator,
    eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_one, eval_X, legendreJ]
  rw [sub_eq_zero, div_eq_iff hd]

end ArithCoh.Parshin.IterationThirtySeven
