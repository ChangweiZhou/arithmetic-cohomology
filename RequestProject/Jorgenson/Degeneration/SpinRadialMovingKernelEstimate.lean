module
public import RequestProject.Jorgenson.Degeneration.SpinRadialMovingPointEstimate
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernel

/-! The SAME original native mode kernel has a point-dependent warp majorant
with a time constant independent of radial position and neck length. -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem spinRadialCanonicalKernel_moving_frequency_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (r s : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht r s‖ ≤
      radialMovingRieszCoefficient (t / 2) * |warp ℓ r * warp ℓ s| / frequency n (1 / 2) ^ 2 := by
  let B := radialMovingRieszCoefficient (t / 2)
  let k := frequency n (1 / 2)
  have hB : 0 ≤ B := radialMovingRieszCoefficient_nonneg (half_pos ht)
  have hx := radialModeHeatPointRiesz_moving_norm_sq ℓ hℓ n (half_pos ht) r
  have hy := radialModeHeatPointRiesz_moving_norm_sq ℓ hℓ n (half_pos ht) s
  have hh := norm_inner_le_norm (𝕜 := ℂ)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) r)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) s)
  change ‖inner ℂ _ _‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg hB (abs_nonneg _)) (sq_nonneg k))).mp
  calc
    _ ≤ ‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) r‖ ^ 2 *
        ‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) s‖ ^ 2 := by
      have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh
      simpa only [mul_pow] using hs
    _ ≤ (B * warp ℓ r ^ 2 / k ^ 2) * (B * warp ℓ s ^ 2 / k ^ 2) :=
      mul_le_mul hx hy (sq_nonneg _) (div_nonneg (mul_nonneg hB (sq_nonneg _)) (sq_nonneg _))
    _ = _ := by
      rw [div_mul_div_comm,div_pow,mul_pow,sq_abs,mul_pow]
      ring

end ArithCoh.Jorgenson.Degeneration.Spin
