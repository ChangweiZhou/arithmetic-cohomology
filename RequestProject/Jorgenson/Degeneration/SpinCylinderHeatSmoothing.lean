module
public import RequestProject.Jorgenson.Degeneration.SpinHeatSmoothingMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatGenerator

/-! # First Laplacian smoothing bound uniform in the pinching length -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- This bound is independent of ℓ and uses the actual original cylinder resolvent. -/
theorem cylinderHeat_laplacian_opNorm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖cylinderHeatForcing ℓ hℓ t - cylinderHeatPositiveTime ℓ hℓ t‖ ≤ Real.exp (-1) / t := by
  have he : cfc (p := IsSelfAdjoint)
      (fun x => heatInverseResolventMultiplier t x - heatResolventMultiplier t x)
        (cylinderResolvent ℓ hℓ) = cylinderHeatForcing ℓ hℓ t - cylinderHeatPositiveTime ℓ hℓ t := by
    rw [cfc_sub (p := IsSelfAdjoint) (heatInverseResolventMultiplier t)
      (heatResolventMultiplier t) (cylinderResolvent ℓ hℓ)
      (heatInverseResolventMultiplier_contDiff ht).continuous.continuousOn
      (heatResolventMultiplier_contDiff ht).continuous.continuousOn]
    rfl
  rw [← he]
  apply norm_cfc_le (div_pos (Real.exp_pos _) ht).le
  intro x hx
  have hb := cylinderResolvent_spectrum_bounds ℓ hℓ hx
  have hm := heatGeneratorMultiplier_bounds ht hb.1 hb.2
  simpa only [Real.norm_eq_abs, abs_of_nonneg hm.1] using hm.2

/-- Quantitative smoothing for the SAME unbounded operator, not an assumed bounded
surrogate. The right-hand side is uniform in cylinder length. -/
theorem cylinderHeat_laplacian_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (u : CylinderL2) :
    ‖closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t u, cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩‖ ≤
      (Real.exp (-1) / t) * ‖u‖ := by
  rw [cylinderHeat_laplacian_action ℓ hℓ ht u]
  change ‖(cylinderHeatForcing ℓ hℓ t - cylinderHeatPositiveTime ℓ hℓ t) u‖ ≤ _
  exact ((cylinderHeatForcing ℓ hℓ t - cylinderHeatPositiveTime ℓ hℓ t).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (cylinderHeat_laplacian_opNorm_le ℓ hℓ ht) (norm_nonneg u))

end ArithCoh.Jorgenson.Degeneration.Spin
