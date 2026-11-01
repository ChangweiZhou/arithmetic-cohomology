module

public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import RequestProject.Jorgenson.ForwardKroneckerRowRemainder
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Original real Kronecker row at s=1: exact continuum normalization

The actual row remainder was constructed for p>1/2 with its genuine
sum and continuum integral. At p=1 the integral is pi/m, not a free
normalization value. This follows from the actual Gamma-Gaussian
continuum row at m=1 and the honest variable substitution x=m*u.

This module also proves the exact factor 2 between the positive
half-line integral and the full real-line integral from evenness.
These are prerequisites for identifying the actual real row with
the already staged complex cotangent Mittag-Leffler row formula.

The actual continuum normalization is proved from the original integral;
validation status is recorded separately in the accompanying audit note.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- Concrete integral of the actual reciprocal quadratic at scale one. -/
theorem actualRealRowKernel_one_integral_unit :
    (∫ x : ℝ, actualRealRowKernel 1 1 x) = Real.pi := by
  have h := reciprocalQuadratic_integral 1 (by norm_num : (1 / 2 : ℝ) < 1)
  have heq (x : ℝ) :
      actualRealRowKernel 1 1 x = (1 / (1 + x ^ 2)) ^ (1 : ℝ) := by
    simp [actualRealRowKernel]
  simp_rw [heq]
  rw [h]
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq,
    Real.sq_sqrt Real.pi_pos.le, Real.mul_self_sqrt Real.pi_pos.le]

/-- The actual continuum contribution to the m-th square Epstein row
is pi/m. All dependence on m is via the proved scaling substitution. -/
theorem actualRealRowKernel_one_integral_full (m : ℝ)
    (hm : 0 < m) :
    (∫ x : ℝ, actualRealRowKernel m 1 x) = Real.pi / m := by
  have heq (x : ℝ) :
      actualRealRowKernel m 1 x =
        (1 / m ^ 2) * actualRealRowKernel 1 1 (x / m) := by
    simp only [actualRealRowKernel, Real.rpow_one]
    have hd : m ^ 2 + x ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (sq_nonneg x))
    have hs : 1 + (x / m) ^ 2 ≠ 0 := by positivity
    field_simp [hm.ne', hd, hs] <;> ring
  simp_rw [heq]
  rw [integral_const_mul,
    Measure.integral_comp_div (actualRealRowKernel 1 1) m,
    abs_of_pos hm, smul_eq_mul,
    actualRealRowKernel_one_integral_unit]
  field_simp [hm.ne'] <;> ring

/-- The actual row kernel at p=1 is even; this is not an assumption
about a hypothetical model heat trace. -/
theorem actualRealRowKernel_one_even (m : ℝ) :
    (fun x : ℝ => actualRealRowKernel m 1 x).Even := by
  intro x
  simp [actualRealRowKernel]

/-- Full continuum row integral is exactly twice the half-line one.
The proof uses Mathlib's genuine measurable partition and x↦-x
change of variables. -/
theorem actualRealRowKernel_one_integral_half (m : ℝ)
    (hm : 1 ≤ m) :
    2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel m 1 x) =
      Real.pi / m := by
  let f : ℝ → ℝ := actualRealRowKernel m 1
  have hint : Integrable f :=
    actualRealRowKernel_integrable m 1 hm (by norm_num)
  have hneg :
      (∫ x : ℝ in Iic 0, f x) =
      ∫ x : ℝ in Ioi 0, f x := by
    calc
      (∫ x : ℝ in Iic 0, f x) =
          ∫ x : ℝ in Ioi 0, f (-x) := by
            simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact actualRealRowKernel_one_even m x
  have hwhole : (∫ x : ℝ, f x) = Real.pi / m :=
    actualRealRowKernel_one_integral_full m
      (lt_of_lt_of_le zero_lt_one hm)
  rw [← integral_add_compl (s := Ioi 0) (by simp) hint,
      compl_Ioi, hneg] at hwhole
  simpa only [two_mul] using hwhole

end ArithCoh.Jorgenson.ForwardKronecker
