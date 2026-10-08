import RequestProject.Parshin.PrymDoubleConicPell.Pell

/-!
Conditional numerical consumers, with the finite section degree, the log
norm of that same section, and Faltings delta kept as separate inputs.
The actual geometric metric/plumbing and arithmetic Noether identities
are not constructed in this file. No final W estimate is an input.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymDoubleConicPell

/-- The secondary log L terms cancel exactly; no loglog=o(log) argument
and no bounded-delta assumption is used. N denotes the unsquared log norm. -/
theorem noether_loglog_cancellation
    {F N W D delta constant x L CF CN CD Cdelta : ℝ}
    (hNoether : 12*(F-N) = W+D+delta+constant)
    (hFinite : |F-3*x| ≤ CF)
    (hNorm : |N-(1/2:ℝ)*Real.log L| ≤ CN)
    (hBoundary : |D-24*x| ≤ CD)
    (hDelta : |delta-((11/9:ℝ)*L-6*Real.log L)| ≤ Cdelta) :
    |W-(12*x-(11/9:ℝ)*L)| ≤ 12*CF+12*CN+CD+Cdelta+|constant| := by
  obtain ⟨hflo, hfhi⟩ := abs_le.mp hFinite
  obtain ⟨hnlo, hnhi⟩ := abs_le.mp hNorm
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hBoundary
  obtain ⟨hδlo, hδhi⟩ := abs_le.mp hDelta
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le constant, le_abs_self constant]

theorem pell_noether_error
    (n : ℕ) {F N W D delta constant CF CN CD Cdelta : ℝ}
    (hNoether : 12*(F-N) = W+D+delta+constant)
    (hFinite : |F-3*Real.log (denominator n)| ≤ CF)
    (hNorm : |N-(1/2:ℝ)*Real.log (nodeLength n)| ≤ CN)
    (hBoundary : |D-24*Real.log (denominator n)| ≤ CD)
    (hDelta : |delta-((11/9:ℝ)*nodeLength n-6*Real.log (nodeLength n))| ≤ Cdelta) :
    |W+(11/9:ℝ)*Real.log 2-(86/9:ℝ)*Real.log (denominator n)| ≤
      12*CF+12*CN+CD+Cdelta+|constant| := by
  have h := noether_loglog_cancellation hNoether hFinite hNorm hBoundary hDelta
  rw [nodeLength_exact] at h
  convert h using 1 <;> congr 1 <;> ring

theorem pell_noether_unshifted_error
    (n : ℕ) {F N W D delta constant CF CN CD Cdelta : ℝ}
    (hNoether : 12*(F-N) = W+D+delta+constant)
    (hFinite : |F-3*Real.log (denominator n)| ≤ CF)
    (hNorm : |N-(1/2:ℝ)*Real.log (nodeLength n)| ≤ CN)
    (hBoundary : |D-24*Real.log (denominator n)| ≤ CD)
    (hDelta : |delta-((11/9:ℝ)*nodeLength n-6*Real.log (nodeLength n))| ≤ Cdelta) :
    |W-(86/9:ℝ)*Real.log (denominator n)| ≤
      12*CF+12*CN+CD+Cdelta+|constant|+(11/9:ℝ)*Real.log 2 := by
  have h := pell_noether_error n hNoether hFinite hNorm hBoundary hDelta
  have h2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith

/-- Conditional on independent finite, Hodge and delta inputs, the ratio
is 43/108. This is not an unconditional theorem about stable curves. -/
theorem conditional_pell_ratio_limit
    {F N W D delta : ℕ → ℝ} {constant CF CN CD Cdelta : ℝ}
    (hNoether : ∀ n, 12*(F n-N n) = W n+D n+delta n+constant)
    (hFinite : ∀ n, |F n-3*Real.log (denominator n)| ≤ CF)
    (hNorm : ∀ n, |N n-(1/2:ℝ)*Real.log (nodeLength n)| ≤ CN)
    (hBoundary : ∀ n, |D n-24*Real.log (denominator n)| ≤ CD)
    (hDelta : ∀ n, |delta n-((11/9:ℝ)*nodeLength n-6*Real.log (nodeLength n))| ≤ Cdelta) :
    Tendsto (fun n => W n/D n) atTop (𝓝 (43/108:ℝ)) ∧
    Tendsto D atTop atTop := by
  have hW n := pell_noether_unshifted_error n (hNoether n) (hFinite n)
    (hNorm n) (hBoundary n) (hDelta n)
  refine ⟨?_, Transition.denominator_atTop denominator_log_atTop (by norm_num) hBoundary⟩
  convert Transition.bounded_ratio_limit denominator_log_atTop
    (by norm_num : (24:ℝ) ≠ 0) hW hBoundary using 1
  norm_num

theorem pell_slope_differs_from_integer_tail : (43/108:ℝ) ≠ 5/13 := by norm_num

end ArithCoh.Parshin.PrymDoubleConicPell
