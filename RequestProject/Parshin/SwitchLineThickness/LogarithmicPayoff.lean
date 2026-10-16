import RequestProject.Parshin.SwitchLineThickness.LogicalGaps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Payoff
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

/-- The local parameter at a two-torsion cusp is quadratic in the elliptic
uniformizer. The approximation and geometric local comparison are inputs;
this theorem does not assert an inhomogeneous approximation theorem. -/
theorem quadratic_cusp_allowance (n distance error A B : ℝ)
    (hn : 0<n) (hdist : 0 ≤ distance) (herror : 0<error)
    (hA : 0<A) (hB : 0<B) (happrox : distance ≤ A/n)
    (hlocal : error ≤ B*distance^2) :
    2*Real.log n-Real.log (B*A^2) ≤ -Real.log error := by
  have hsq : distance^2 ≤ (A/n)^2 := sq_le_sq₀ hdist (by positivity) |>.mpr happrox
  have he : error ≤ (B*A^2)/n^2 := by
    calc
      error ≤ B*distance^2 := hlocal
      _ ≤ B*(A/n)^2 := mul_le_mul_of_nonneg_left hsq hB.le
      _ = (B*A^2)/n^2 := by ring
  have hh := Real.log_le_log herror he
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
  norm_num at hh
  linarith

theorem parameter_height_allowance (n H ell A C : ℝ)
    (hn : 0<n) (hH : 0<H) (hA : 0<A)
    (hheight : H ≤ A*n^2) (hell : 2*Real.log n-C ≤ ell) :
    Real.log H-(Real.log A+C) ≤ ell := by
  have hh := Real.log_le_log hH hheight
  rw [Real.log_mul (ne_of_gt hA) (by positivity),Real.log_pow] at hh
  norm_num at hh
  linarith

theorem conditional_score_lower (T d H ell E C metricError D : ℝ)
    (hT : Score.ordinary H ell 0 0-metricError ≤ T)
    (hd : 3*d ≤ 4*H-ell-2*E+C) (hE : 0 ≤ E)
    (hell : Real.log H-D ≤ ell) :
    Real.log H-(D+C+metricError) ≤ Budget.score T d := by
  have h := Gaps.conditional_payoff T d H ell E C metricError hT hd
  linarith

/-- A genuine unbounded payoff follows IF the two-sided field/metric
accounts and a suitable approximation subsequence are supplied. -/
theorem logarithmic_escape (H S : ℕ → ℝ) (C : ℝ)
    (hH : Filter.Tendsto H Filter.atTop Filter.atTop)
    (hS : ∀ n, Real.log (H n)-C ≤ S n) :
    Filter.Tendsto S Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(Real.tendsto_log_atTop.comp hH).eventually_ge_atTop (b+C)] with n hn
  have hs := hS n
  change b+C ≤ Real.log (H n) at hn
  linarith
end ArithCoh.Parshin.SwitchLineThickness.Payoff
