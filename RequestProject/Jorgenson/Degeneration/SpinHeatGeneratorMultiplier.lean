module
public import RequestProject.Jorgenson.Degeneration.SpinHeatMultiplierJoint

/-! # Smooth inverse-resolvent heat multiplier for the actual generator domain -/
@[expose] public noncomputable section
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

def heatInverseResolventMultiplier (t x : ℝ) : ℝ := x⁻¹ * heatResolventMultiplier t x

theorem heatInverseResolventMultiplier_glue {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatInverseResolventMultiplier t x =
      (Real.exp t / t) * ((x / t)⁻¹ * expNegInvGlue (x / t)) := by
  rw [heatInverseResolventMultiplier, heatResolventMultiplier_eq_glue ht]
  by_cases hx : x = 0
  · subst x
    simp
  · rw [inv_div]
    field_simp


theorem heatInverseResolventMultiplier_contDiff {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (heatInverseResolventMultiplier t) := by
  have hc : ContDiff ℝ ∞ (fun y : ℝ => y⁻¹ * expNegInvGlue y) := by
    simpa only [Polynomial.eval_X] using
      (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) Polynomial.X)
  have h : ContDiff ℝ ∞ (fun x : ℝ =>
      (Real.exp t / t) * ((x / t)⁻¹ * expNegInvGlue (x / t))) :=
    contDiff_const.mul (hc.comp (contDiff_id.div_const t))
  have he : heatInverseResolventMultiplier t = (fun x : ℝ =>
      (Real.exp t / t) * ((x / t)⁻¹ * expNegInvGlue (x / t))) :=
    funext (heatInverseResolventMultiplier_glue ht)
  rw [he]
  exact h

theorem heatInverseResolventMultiplier_cancel (t x : ℝ) :
    x * heatInverseResolventMultiplier t x = heatResolventMultiplier t x := by
  by_cases hx : x = 0
  · subst x
    simp [heatInverseResolventMultiplier, heatResolventMultiplier]
  · rw [heatInverseResolventMultiplier, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

end ArithCoh.Jorgenson.Degeneration.Spin
