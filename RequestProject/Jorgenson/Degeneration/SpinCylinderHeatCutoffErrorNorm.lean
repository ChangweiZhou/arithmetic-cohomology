module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffTimeContinuity

/-! The actual native cutoff error has the integrable first-derivative heat singularity. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeatCutoffError_norm (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (φ : RadialTest) (u : CylinderL2) :
    ‖cylinderHeatCutoffError ℓ hℓ ht φ u‖ ≤
      (2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ * Real.sqrt (Real.exp (-1) / t + 1 / 2) +
        ‖radialTestBoundedContinuous (testDeriv (testDeriv φ))‖) * ‖u‖ := by
  let F := radialTestBoundedContinuous (testDeriv φ)
  let G := radialTestBoundedContinuous (testDeriv (testDeriv φ))
  let x := cylinderRadialBoundedMultiplier F (cylinderRadialHeatDerivative ℓ hℓ ht u)
  let y := cylinderRadialBoundedMultiplier G (cylinderHeatPositiveTime ℓ hℓ t u)
  have hx : ‖x‖ ≤ ‖F‖ * (Real.sqrt (Real.exp (-1) / t + 1 / 2) * ‖u‖) :=
    (cylinderRadialBoundedMultiplier_norm F _).trans
      (mul_le_mul_of_nonneg_left (cylinderRadialHeatDerivative_norm ℓ hℓ ht u) (norm_nonneg F))
  have hh : ‖cylinderHeatPositiveTime ℓ hℓ t u‖ ≤ ‖u‖ := by
    have h := (cylinderHeatPositiveTime ℓ hℓ t).le_opNorm u
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (cylinderHeatPositiveTime_norm_le ℓ hℓ ht.le) (norm_nonneg u))
  have hy : ‖y‖ ≤ ‖G‖ * ‖u‖ :=
    (cylinderRadialBoundedMultiplier_norm G _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg G))
  change ‖-(x + x) - y‖ ≤ _
  have h1 := norm_sub_le (-(x + x)) y
  rw [norm_neg] at h1
  have h2 := norm_add_le x x
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
