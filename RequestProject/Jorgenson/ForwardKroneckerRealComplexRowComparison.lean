module

public import RequestProject.Jorgenson.ForwardKroneckerActualRowAtOne
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Identifying the actual real Kronecker row with the cotangent row

This bridges two INDEPENDENT genuine producers, not two definitions of a
postulated constant.

* The real row is a sum of the original reciprocal-square kernel minus
  its actually integrated continuum row.
* The complex row is constructed from the genuine cotangent
  Mittag-Leffler series, with the zero n-mode included explicitly.

Complex.ofReal_tsum identifies the two infinite sums term-by-term.
The separately proved real integral pi/m identifies their subtraction.
Thus the previously obtained cotangent evaluation determines the ACTUAL
real residual at s=1, including its 2*pi numerator.

No Lean compilation or CI; this is an unverified source-level candidate.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- This is not an assertion about arbitrary complex rows: the two
constructed square-real and cotangent-complex expressions agree on
their common REAL positive scale parameter. -/
theorem actualRealRowResidual_one_cast (m : ℝ) (hm : 1 ≤ m) :
    (actualRealRowResidual m 1 : ℂ) = kroneckerRowRemainder m := by
  have hzero :
      (actualRealRowKernel m 1 0 : ℂ) = 1 / (m : ℂ) ^ 2 := by
    simp [actualRealRowKernel, Real.rpow_one]
  have hsum :
      (((∑' n : ℕ, actualRealRowKernel m 1 ((n : ℝ) + 1)) : ℝ) : ℂ) =
      ∑' n : ℕ, (1 : ℂ) /
        ((m : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [actualRealRowKernel, Real.rpow_one]
    push_cast <;> rfl
  have hint :
      ((2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel m 1 x) : ℝ) : ℂ) =
      (Real.pi : ℂ) / (m : ℂ) := by
    exact_mod_cast actualRealRowKernel_one_integral_half m hm
  unfold kroneckerRowRemainder kroneckerRowSum kroneckerRowIntegral
  rw [← hzero, ← hsum, ← hint]
  simp only [actualRealRowResidual, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Nat.cast_add, Nat.cast_one] <;> ring

/-- A value of the ACTUAL real row at s=1, derived from the preceding
real/complex identification and the cotangent Mittag-Leffler theorem. -/
theorem actualRealRowResidual_one_eq_nome (m : ℝ) (hm : 1 ≤ m) :
    actualRealRowResidual m 1 =
      2 * Real.pi * Real.exp (-2 * Real.pi * m) /
        (m * (1 - Real.exp (-2 * Real.pi * m))) := by
  have hc :
      (actualRealRowResidual m 1 : ℂ) =
        (2 * (Real.pi : ℂ) * (kroneckerNome m : ℂ)) /
          ((m : ℂ) * (1 - (kroneckerNome m : ℂ))) := by
    calc
      _ = kroneckerRowRemainder m := actualRealRowResidual_one_cast m hm
      _ = _ := kroneckerRowRemainder_eq m (lt_of_lt_of_le zero_lt_one hm)
  unfold kroneckerNome at hc
  have hr :
      (actualRealRowResidual m 1 : ℂ) =
        (((2 * Real.pi * Real.exp (-2 * Real.pi * m)) /
          (m * (1 - Real.exp (-2 * Real.pi * m)))) : ℝ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_ofNat] using hc
  exact Complex.ofReal_injective hr

end ArithCoh.Jorgenson.ForwardKronecker
