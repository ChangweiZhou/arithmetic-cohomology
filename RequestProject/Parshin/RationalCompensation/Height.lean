import RequestProject.Parshin.RationalCompensation.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
namespace ArithCoh.Parshin.RationalCompensation

noncomputable def rationalSize (u v : ℤ) : ℝ := max |(u : ℝ)| ((v : ℝ) / 2)

 theorem rational_size_sq_bound (u v : ℤ) (h : Primitive u v) (hv : 0 < v) :
    rationalSize u v ^ 2 ≤ (oddPart u v : ℝ) := by
  obtain ⟨hu, hvb⟩ := rational_compensation u v h
  have hu' : (u : ℝ)^2 ≤ (oddPart u v : ℝ) := by exact_mod_cast hu
  have hv' : (v : ℝ)^2 ≤ 4 * (oddPart u v : ℝ) := by exact_mod_cast hvb
  unfold rationalSize
  rcases le_total |(u : ℝ)| ((v : ℝ)/2) with hc | hc
  · rw [max_eq_right hc]; nlinarith
  · rw [max_eq_left hc, sq_abs]; exact hu'

 theorem logarithmic_compensation (u v : ℤ) (h : Primitive u v) (hv : 0 < v) :
    Real.log (rationalSize u v) ≤ 2 * Real.log (oddPart u v : ℝ) / 4 := by
  have hp : 0 < rationalSize u v := by
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    exact lt_of_lt_of_le (by positivity : (0:ℝ)<(v:ℝ)/2) (le_max_right _ _)
  have hb := rational_size_sq_bound u v h hv
  have hl := Real.log_le_log (sq_pos_of_pos hp) hb
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith

/-- The denominator correction is exactly the logarithm of the rational size. -/
theorem numerator_correction_identity (u v : ℤ) (hu : u ≠ 0) :
    Real.log |(u : ℝ)| + Real.log (max 1 ((v : ℝ) / (2 * |(u : ℝ)|))) =
      Real.log (rationalSize u v) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  have hp : 0 < |(u : ℝ)| := abs_pos.mpr hu'
  have he : |(u : ℝ)| * max 1 ((v : ℝ) / (2 * |(u : ℝ)|)) = rationalSize u v := by
    unfold rationalSize
    rw [mul_max_of_nonneg _ _ (le_of_lt hp), mul_one]
    congr 1
    field_simp
  have hm : 0 < max 1 ((v : ℝ) / (2 * |(u : ℝ)|)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← Real.log_mul (ne_of_gt hp) (ne_of_gt hm), he]

theorem rational_logarithmic_bound (u v : ℤ) (h : Primitive u v)
    (hu : u ≠ 0) (hv : 0 < v) :
    Real.log |(u : ℝ)| + Real.log (max 1 ((v : ℝ) / (2 * |(u : ℝ)|))) ≤
      2 * Real.log (oddPart u v : ℝ) / 4 := by
  rw [numerator_correction_identity u v hu]
  exact logarithmic_compensation u v h hv

end ArithCoh.Parshin.RationalCompensation
