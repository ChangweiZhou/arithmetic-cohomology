module

public import RequestProject.Jorgenson.ForwardPeriodPerturbation
public import RequestProject.Jorgenson.ForwardThetaMetricLog
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Jorgenson forward: actual imaginary determinant under a period error

The exact complex period perturbation from ForwardThetaPeriodLipschitz
also changes the imaginary determinant. This file extracts the error
from the actual three entries of a symmetric matrix; it does not
introduce determinant convergence as a new assumption.

No geometric Fay period theorem is asserted. Source requires Lean elaboration.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Explicit, nonnegative determinant error made from the *actual* entries. -/
def periodDeterminantErrorBudget (a d κ r s t : ℝ) : ℝ :=
  |a * t| + |(a * d ^ 2 + κ) * r| + |2 * a * d * s| + |r * t| + |s ^ 2|

/-- Purely algebraic determinant error, using the already established
exact determinant identity. -/
theorem periodDeterminant_error_le (a d κ r s t : ℝ) :
    |perturbedImagDeterminant a d κ r s t - a * κ| ≤
      periodDeterminantErrorBudget a d κ r s t := by
  let A : ℝ := a * t
  let B : ℝ := (a * d ^ 2 + κ) * r
  let C : ℝ := 2 * a * d * s
  let D : ℝ := r * t
  let E : ℝ := s ^ 2
  have h1 : |A + B| ≤ |A| + |B| := abs_add_le A B
  have h2 : |A + B - C| ≤ |A + B| + |C| := by
    have h := abs_add_le (A + B) (-C)
    rwa [abs_neg, ← sub_eq_add_neg] at h
  have h3 : |A + B - C + D| ≤ |A + B - C| + |D| :=
    abs_add_le (A + B - C) D
  have h4 : |A + B - C + D - E| ≤ |A + B - C + D| + |E| := by
    have h := abs_add_le (A + B - C + D) (-E)
    rwa [abs_neg, ← sub_eq_add_neg] at h
  have htotal : |A + B - C + D - E| ≤
      |A| + |B| + |C| + |D| + |E| := by linarith
  rw [perturbedImagDeterminant_sub]
  simpa only [A, B, C, D, E, periodDeterminantErrorBudget] using htotal

/-- Explicit budget is nonnegative regardless of the signs of errors. -/
theorem periodDeterminantErrorBudget_nonneg (a d κ r s t : ℝ) :
    0 ≤ periodDeterminantErrorBudget a d κ r s t := by
  unfold periodDeterminantErrorBudget
  positivity

/-- The determinant of the perturbed imaginary period block stays positive
once its explicit error budget is at most half the original determinant. -/
theorem perturbedImagDeterminant_pos_of_budget (a d κ r s t : ℝ)
    (ha : 0 < a) (hκ : 0 < κ)
    (hsmall : 2 * periodDeterminantErrorBudget a d κ r s t ≤ a * κ) :
    0 < perturbedImagDeterminant a d κ r s t := by
  have hD : 0 < a * κ := mul_pos ha hκ
  have hbound := periodDeterminant_error_le a d κ r s t
  have hleft := (abs_le.mp hbound).1
  linarith

/-- Actual logarithmic determinant error, with no asymptotic notation. -/
theorem perturbedImagDeterminant_log_error (a d κ r s t : ℝ)
    (ha : 0 < a) (hκ : 0 < κ)
    (hsmall : 2 * periodDeterminantErrorBudget a d κ r s t ≤ a * κ) :
    |Real.log (perturbedImagDeterminant a d κ r s t) - Real.log (a * κ)| ≤
      2 * periodDeterminantErrorBudget a d κ r s t / (a * κ) := by
  exact log_abs_diff_le_of_small_error
    (perturbedImagDeterminant a d κ r s t) (a * κ)
    (periodDeterminantErrorBudget a d κ r s t)
    (mul_pos ha hκ) (periodDeterminantErrorBudget_nonneg a d κ r s t)
    hsmall (periodDeterminant_error_le a d κ r s t)

/-- The square root in the normalized theta metric halves the log error. -/
theorem perturbedImagDeterminant_sqrt_log_error (a d κ r s t : ℝ)
    (ha : 0 < a) (hκ : 0 < κ)
    (hsmall : 2 * periodDeterminantErrorBudget a d κ r s t ≤ a * κ) :
    |Real.log (Real.sqrt (perturbedImagDeterminant a d κ r s t)) -
      Real.log (Real.sqrt (a * κ))| ≤
      periodDeterminantErrorBudget a d κ r s t / (a * κ) := by
  have hp := perturbedImagDeterminant_pos_of_budget a d κ r s t ha hκ hsmall
  have hD : 0 < a * κ := mul_pos ha hκ
  have hlog := perturbedImagDeterminant_log_error a d κ r s t ha hκ hsmall
  rw [Real.log_sqrt hp.le, Real.log_sqrt hD.le]
  have hs : |(Real.log (perturbedImagDeterminant a d κ r s t) -
      Real.log (a * κ)) / 2| ≤
      (2 * periodDeterminantErrorBudget a d κ r s t / (a * κ)) / 2 := by
    rw [abs_div, abs_two]
    gcongr
  convert hs using 1 <;> ring


/-- Entrywise control of all three imaginary-period errors gives a fully
explicit bound. This replaces the exact five-term budget by a single
checkable norm bound delta. -/
theorem periodDeterminantErrorBudget_le_entrywise (a d κ r s t δ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hr : |r| ≤ δ) (hs : |s| ≤ δ) (ht : |t| ≤ δ) :
    periodDeterminantErrorBudget a d κ r s t ≤
      δ * (a * (1 + |d|) ^ 2 + κ) + 2 * δ ^ 2 := by
  have hcoef : 0 ≤ a * d ^ 2 + κ := by positivity
  have htr : |a * t| ≤ a * δ := by
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left ht ha.le
  have hrr : |(a * d ^ 2 + κ) * r| ≤ (a * d ^ 2 + κ) * δ := by
    rw [abs_mul, abs_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_left hr hcoef
  have hsr : |2 * a * d * s| ≤ 2 * a * |d| * δ := by
    calc
      |2 * a * d * s| = (2 * a) * |d| * |s| := by
        rw [show 2 * a * d * s = (2 * a) * d * s by ring,
            abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
      _ ≤ 2 * a * |d| * δ := by
        exact mul_le_mul_of_nonneg_left hs
          (mul_nonneg (by positivity) (abs_nonneg d))
  have hrt : |r * t| ≤ δ ^ 2 := by
    rw [abs_mul]
    calc
      |r| * |t| ≤ δ * |t| := mul_le_mul_of_nonneg_right hr (abs_nonneg t)
      _ ≤ δ * δ := mul_le_mul_of_nonneg_left ht hδ
      _ = δ ^ 2 := by ring
  have hss : |s ^ 2| ≤ δ ^ 2 := by
    rw [abs_pow]
    have hprod := mul_nonneg (sub_nonneg.mpr hs)
      (add_nonneg hδ (abs_nonneg s))
    nlinarith
  unfold periodDeterminantErrorBudget
  calc
    |a * t| + |(a * d ^ 2 + κ) * r| + |2 * a * d * s| +
        |r * t| + |s ^ 2| ≤
        a * δ + (a * d ^ 2 + κ) * δ +
          2 * a * |d| * δ + δ ^ 2 + δ ^ 2 := by
            linarith
    _ = δ * (a * (1 + |d|) ^ 2 + κ) + 2 * δ ^ 2 := by
      linear_combination (-(a * δ)) * sq_abs d

end ArithCoh.Jorgenson.ForwardThetaGaussian
