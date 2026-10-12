import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! An actual homogeneous height-norm calculation for t ↦ t²−1.
For reduced integer (m,n), identifying these norms with the absolute Weil
heights uses the separately proved numerator/denominator coprimality. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IndependentRegulator

theorem picard_homogeneous_norm_bounds (m n : ℝ) :
    max (m^2) (n^2)/2 ≤ max |m^2-n^2| (n^2) ∧
    max |m^2-n^2| (n^2) ≤ max (m^2) (n^2) := by
  have hm := sq_nonneg m
  have hn := sq_nonneg n
  have low := le_abs_self (m^2-n^2)
  have hi := abs_le.mpr
    (show -(max (m^2) (n^2)) ≤ m^2-n^2 ∧ m^2-n^2 ≤ max (m^2) (n^2) by
      constructor
      · have h := le_max_right (m^2) (n^2); linarith
      · have h := le_max_left (m^2) (n^2); linarith)
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply max_le
    · have h₁ := le_max_left |m^2-n^2| (n^2)
      have h₂ := le_max_right |m^2-n^2| (n^2)
      linarith
    · have h := le_max_right |m^2-n^2| (n^2)
      have hz : 0 ≤ max |m^2-n^2| (n^2) := le_trans hn h
      linarith
  · exact max_le hi (le_max_right _ _)

/-- Uniform log-height error, proved from the actual homogeneous norms.
The parameter exclusion needed here is only (m,n) ≠ (0,0). -/
theorem picard_homogeneous_log_error (m n : ℝ)
    (nonzero : 0 < max (m^2) (n^2)) :
    |Real.log (max |m^2-n^2| (n^2)) - Real.log (max (m^2) (n^2))| ≤
      Real.log 2 := by
  let M := max (m^2) (n^2)
  let P := max |m^2-n^2| (n^2)
  obtain ⟨lo, hi⟩ := picard_homogeneous_norm_bounds m n
  have hM : 0 < M := nonzero
  have hhalf : 0 < M/2 := div_pos hM (by norm_num)
  have hP : 0 < P := lt_of_lt_of_le hhalf lo
  have loglo := Real.log_le_log hhalf lo
  have loghi := Real.log_le_log hP hi
  have logtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have logdiv : Real.log (M/2) = Real.log M-Real.log 2 :=
    Real.log_div (ne_of_gt hM) (by norm_num)
  change |Real.log P-Real.log M| ≤ Real.log 2
  apply abs_le.mpr
  rw [logdiv] at loglo
  constructor <;> linarith

end ArithCoh.Parshin.IndependentRegulator
