import RequestProject.Parshin.PrymDoubleConicPell.Cofactor
import RequestProject.Parshin.PrymDoubleConicPell.Pell

/-!
Unconditional arithmetic of the actual homogeneous boundary section on
the primitive norm +1 Pell path. Stable discriminant comparison is a
separate premise in the final consumer, never identified by definition.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymDoubleConicPell

def boundaryCoordinate (n : ℕ) : ℤ := homogeneousBoundary (pell n).2 (pell n).1

theorem boundaryCoordinate_factor (n : ℕ) :
    boundaryCoordinate n = -homogeneousCofactor (pell n).2 (pell n).1 := by
  have hn : 2*(pell n).2^2-(pell n).1^2 = -1 := by linarith [pell_norm n]
  unfold boundaryCoordinate
  rw [homogeneousBoundary_factor, hn]
  ring

theorem boundaryCoordinate_real (n : ℕ) :
    (boundaryCoordinate n : ℝ) = -denominator n^24 * cofactorValue (parameter n) := by
  have hv : ((pell n).1:ℝ) ≠ 0 := by simpa [denominator] using (denominator_pos n).ne'
  have h := homogeneousCofactor_real (pell n).2 (pell n).1 hv
  rw [boundaryCoordinate_factor, Int.cast_neg, h]
  simp only [parameter, denominator, div_pow]
  ring

theorem boundaryCoordinate_negative (n : ℕ) : boundaryCoordinate n < 0 := by
  have hp := cofactorValue_pos (parameter n) (parameter_range n).1 (parameter_range n).2.le
  have h : (boundaryCoordinate n:ℝ) < 0 := by
    rw [boundaryCoordinate_real]
    have hv := pow_pos (denominator_pos n) 24
    nlinarith
  exact_mod_cast h

theorem boundaryCoordinate_ne_zero (n : ℕ) : boundaryCoordinate n ≠ 0 :=
  ne_of_lt (boundaryCoordinate_negative n)

theorem boundary_log_exact (n : ℕ) :
    Real.log |(boundaryCoordinate n:ℝ)| - 24*Real.log (denominator n) =
      Real.log (cofactorValue (parameter n)) := by
  have hv := denominator_pos n
  have hp := cofactorValue_pos (parameter n) (parameter_range n).1 (parameter_range n).2.le
  have hAbs : |(boundaryCoordinate n:ℝ)| = denominator n^24 * cofactorValue (parameter n) := by
    rw [boundaryCoordinate_real]
    have h : -denominator n^24 * cofactorValue (parameter n) =
        -(denominator n^24 * cofactorValue (parameter n)) := by ring
    rw [h, abs_neg, abs_of_pos (mul_pos (pow_pos hv 24) hp)]
  rw [hAbs, Real.log_mul (pow_pos hv 24).ne' hp.ne', Real.log_pow]
  ring

theorem boundary_log_bounds (n : ℕ) :
    Real.log cofactorLower ≤
        Real.log |(boundaryCoordinate n:ℝ)| - 24*Real.log (denominator n) ∧
    Real.log |(boundaryCoordinate n:ℝ)| - 24*Real.log (denominator n) ≤
        Real.log cofactorUpper := by
  rw [boundary_log_exact]
  have hb := cofactorValue_bounds (parameter n) (parameter_range n).1 (parameter_range n).2.le
  exact ⟨Real.log_le_log cofactorLower_pos hb.1,
    Real.log_le_log (cofactorLower_pos.trans_le hb.1) hb.2⟩

def boundaryErrorConstant : ℝ := Real.log cofactorUpper

theorem boundary_log_error (n : ℕ) :
    |Real.log |(boundaryCoordinate n:ℝ)| - 24*Real.log (denominator n)| ≤
      boundaryErrorConstant := by
  have hb := boundary_log_bounds n
  have h0 : 0 ≤ Real.log cofactorLower := Real.log_nonneg (by norm_num [cofactorLower])
  rw [abs_of_nonneg (h0.trans hb.1)]
  exact hb.2

/-- Transfer to a stable boundary mass only when a comparison for the
actual homogeneous section has independently been supplied. -/
theorem boundary_error_from_comparison (n : ℕ) {D C : ℝ}
    (hComparison : |D-Real.log (|(boundaryCoordinate n:ℝ)|)| ≤ C) :
    |D-24*Real.log (denominator n)| ≤ C+boundaryErrorConstant := by
  have ht := abs_add_le (D-Real.log |(boundaryCoordinate n:ℝ)|)
    (Real.log |(boundaryCoordinate n:ℝ)|-24*Real.log (denominator n))
  have heq : D-24*Real.log (denominator n) =
      (D-Real.log |(boundaryCoordinate n:ℝ)|)+
        (Real.log |(boundaryCoordinate n:ℝ)|-24*Real.log (denominator n)) := by ring
  rw [heq]
  exact ht.trans (add_le_add hComparison (boundary_log_error n))

theorem boundary_log_atTop :
    Tendsto (fun n => Real.log |(boundaryCoordinate n:ℝ)|) atTop atTop :=
  Transition.denominator_atTop denominator_log_atTop (by norm_num) boundary_log_error

end ArithCoh.Parshin.PrymDoubleConicPell
