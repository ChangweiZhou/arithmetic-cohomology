module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffCoercivity

/-! # Produced derivative support and native high-mode cutoff error control -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialTestDeriv_zero_outside (φ : RadialTest) {D : Set ℝ} (hD : IsClosed D)
    (hφD : ∀ r ∉ D, φ r = 0) {r : ℝ} (hr : r ∉ D) : testDeriv φ r = 0 := by
  have hs : tsupport (φ : ℝ → ℂ) ⊆ D := by
    apply closure_minimal ?_ hD
    intro x hx
    by_contra hnot
    exact hx (hφD x hnot)
  by_contra hne
  have hh : r ∈ Function.support (deriv (φ : ℝ → ℂ)) := hne
  exact hr (hs (support_deriv_subset hh))

/-- The actual cutoff-derivative error is suppressed by the same ORIGINAL
angular mass estimate; the derivative support and its bound are produced. -/
theorem radialModeHeat_cutoff_derivative_error (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest) (R : ℝ)
    (hφR : ∀ r ∉ Icc (-R) R, φ r = 0) (u : RadialL2) :
    (frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)) *
      ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
        (radialModeHeat ℓ hℓ n t u)‖ ^ 2 ≤
      ‖radialTestBoundedContinuous (testDeriv φ)‖ ^ 2 *
        (Real.exp (-1) / t + (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  have hD : ∀ r ∉ Icc (-R) R, radialTestBoundedContinuous (testDeriv φ) r = 0 :=
    fun r hr => radialTestDeriv_zero_outside φ isClosed_Icc hφR hr
  have he := radialBoundedMultiplier_norm_sq_local_le
    (radialTestBoundedContinuous (testDeriv φ)) measurableSet_Icc hD (norm_nonneg _)
    (fun r => (radialTestBoundedContinuous (testDeriv φ)).norm_coe_le_norm r)
    (radialModeHeat ℓ hℓ n t u)
  have hw := (radialAngularMass_window ℓ (frequency n (1 / 2)) hℓ R
    (radialModeHeat ℓ hℓ n t u)).trans (radialModeHeat_angular_mass ℓ hℓ n ht u)
  have hc : 0 ≤ frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hh := mul_le_mul_of_nonneg_left he hc
  have hb := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖radialTestBoundedContinuous (testDeriv φ)‖)
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
