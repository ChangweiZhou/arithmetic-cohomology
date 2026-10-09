import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The actual real logarithmic expression has slope 26. Identifying it with
odd-place stable boundary is not built into its definition. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyOne

def oddBoundaryExpression (N : ℝ) : ℝ :=
  6*Real.log (N^2-2)+Real.log ((N^2-1)/8)+
    4*Real.log (3*N^2-2)+2*Real.log (N^2+2)

theorem quadratic_log_bounds {N x : ℝ} (hN : 0<N)
    (hl : N^2/9≤x) (hu : x≤3*N^2) :
    2*Real.log N-Real.log 9≤Real.log x ∧
    Real.log x≤2*Real.log N+Real.log 3 := by
  have hsq : 0<N^2 := pow_pos hN 2
  have hxl : 0<x := lt_of_lt_of_le (div_pos hsq (by norm_num)) hl
  have hlow := Real.log_le_log (div_pos hsq (by norm_num)) hl
  have hup := Real.log_le_log hxl hu
  rw [Real.log_div (ne_of_gt hsq) (by norm_num),Real.log_pow] at hlow
  rw [Real.log_mul (by norm_num) (ne_of_gt hsq),Real.log_pow] at hup
  norm_num at hlow hup
  constructor <;> linarith

/-- Uniform O(1) remainder for all real N>=3, not an asserted asymptotic. -/
theorem odd_boundary_growth {N : ℝ} (hN : 3≤N) :
    |oddBoundaryExpression N-26*Real.log N|≤13*Real.log 9 := by
  have hp : 0<N := by linarith
  have hs : 9≤N^2 := by nlinarith
  have ha := quadratic_log_bounds hp (x:=N^2-2) (by nlinarith) (by nlinarith)
  have hb := quadratic_log_bounds hp (x:=(N^2-1)/8) (by linarith) (by nlinarith)
  have hc := quadratic_log_bounds hp (x:=3*N^2-2) (by nlinarith) (by linarith)
  have hd := quadratic_log_bounds hp (x:=N^2+2) (by nlinarith) (by nlinarith)
  have h39 : Real.log 3≤Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
  unfold oddBoundaryExpression
  apply abs_le.mpr;constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

/-- Geometric realization is a separate equality; bounded 2-adic correction
then yields the full boundary estimate needed by the Noether gate. -/
theorem boundary_from_odd_places {N D Dodd Dtwo Ctwo : ℝ} (hN : 3≤N)
    (hOdd : Dodd=oddBoundaryExpression N) (hSplit : D=Dodd+Dtwo)
    (hTwo : |Dtwo|≤Ctwo) :
    |D-26*Real.log N|≤13*Real.log 9+Ctwo := by
  have h := odd_boundary_growth hN
  rw [← hOdd] at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp hTwo
  rw [hSplit]
  apply abs_le.mpr;constructor <;> linarith

end ArithCoh.Parshin.IterationTwentyOne
