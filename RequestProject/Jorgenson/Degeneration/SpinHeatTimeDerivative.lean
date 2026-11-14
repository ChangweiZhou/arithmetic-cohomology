module
public import RequestProject.Jorgenson.Degeneration.SpinHeatGeneratorMultiplier

/-! # Exact time derivative of the actual resolvent heat multiplier -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem heatResolventMultiplier_time_hasDerivAt (t x : ℝ) :
    HasDerivAt (fun s => heatResolventMultiplier s x)
      (heatResolventMultiplier t x - heatInverseResolventMultiplier t x) t := by
  by_cases hx : 0 < x
  · have h := ((hasDerivAt_id t).neg.mul_const (1 / x - 1)).exp
    convert h using 1
    · funext s
      simp only [heatResolventMultiplier, if_pos hx, Pi.neg_apply, id_eq]
    · simp only [heatInverseResolventMultiplier, heatResolventMultiplier, if_pos hx, one_div, Pi.neg_apply, id_eq]
      ring
  · simpa only [heatInverseResolventMultiplier, heatResolventMultiplier, if_neg hx,
      mul_zero, sub_self] using (hasDerivAt_const t (0 : ℝ))

end ArithCoh.Jorgenson.Degeneration.Spin
