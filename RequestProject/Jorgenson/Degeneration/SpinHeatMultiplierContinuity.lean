module
public import RequestProject.Jorgenson.Degeneration.SpinHeatResolventMultiplier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Continuous heat multipliers at the zero end of the actual resolvent spectrum -/
@[expose] public noncomputable section
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem heatResolventMultiplier_eq_glue {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatResolventMultiplier t x = Real.exp t * expNegInvGlue (x / t) := by
  by_cases hx : 0 < x
  · rw [heatResolventMultiplier, if_pos hx, expNegInvGlue,
      if_neg (not_le.mpr (div_pos hx ht)), ← Real.exp_add]
    congr 1
    field_simp
    ring
  · rw [heatResolventMultiplier, if_neg hx,
      expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) ht.le), mul_zero]

theorem heatResolventMultiplier_contDiff {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (heatResolventMultiplier t) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ => Real.exp t * expNegInvGlue (x / t)) :=
    contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const t))
  have he : heatResolventMultiplier t = (fun x : ℝ => Real.exp t * expNegInvGlue (x / t)) :=
    funext (heatResolventMultiplier_eq_glue ht)
  rw [he]
  exact h

end ArithCoh.Jorgenson.Degeneration.Spin
