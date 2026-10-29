module
public import RequestProject.Jorgenson.Degeneration.SpinRadialMovingCollarConstants
public import RequestProject.Jorgenson.Degeneration.SpinRadialWindowKernelBound

/-! Actual original heat point estimates with constants independent of the
radial centre, including ALL angular modes. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialMovingPointCoefficient (t : ℝ) : ℝ := radialMovingPointConstant t + 6 + 4 * (Real.exp (-1) / t)

theorem radialMovingPointCoefficient_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ radialMovingPointCoefficient t := by
  have hh := radialMovingPointConstant_nonneg ht
  unfold radialMovingPointCoefficient
  positivity

theorem radialModeHeat_centered_all_modes (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) (r : ℝ) :
    ‖radialModeHeatBounded ℓ hℓ n ht u r‖ ^ 2 ≤
      (radialMovingPointCoefficient t * ‖u‖ ^ 2) /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (|r| + 2) ^ 2)) := by
  let a := frequency n (1 / 2) ^ 2 / (2 * warp ℓ (|r| + 2) ^ 2)
  have ha : 0 < a := radialModeAngularBarrier_pos ℓ hℓ n _
  have hc := radialMovingPointConstant_nonneg ht
  by_cases hm : 1 ≤ a
  · have hh := radialModeHeat_centered_point_decay ℓ hℓ n ht r hm u
    apply hh.trans
    apply (div_le_div_iff_of_pos_right ha).mpr
    have hq : 0 ≤ 6 + 4 * (Real.exp (-1) / t) := by positivity
    have hm := mul_le_mul_of_nonneg_right (radialCenteredCutoff_point_constant_bound r ht) (sq_nonneg ‖u‖)
    dsimp only [radialMovingPointCoefficient]
    nlinarith [mul_nonneg hq (sq_nonneg ‖u‖)]
  · have hh := radialModeHeatBounded_point_sq ℓ hℓ n ht u r
    have hs : a ≤ 1 := (lt_of_not_ge hm).le
    have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖radialModeHeatBounded ℓ hℓ n ht u r‖)
    apply (le_div_iff₀ ha).mpr
    dsimp only [radialMovingPointCoefficient]
    nlinarith [mul_nonneg hc (sq_nonneg ‖u‖)]

theorem radialModeHeatPointRiesz_centered_norm_sq (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ‖radialModeHeatPointRiesz ℓ hℓ n ht r‖ ^ 2 ≤
      radialMovingPointCoefficient t /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (|r| + 2) ^ 2)) := by
  let Q := radialMovingPointCoefficient t /
    (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (|r| + 2) ^ 2))
  have hQ : 0 ≤ Q := div_nonneg (radialMovingPointCoefficient_nonneg ht)
    (radialModeAngularBarrier_pos ℓ hℓ n _).le
  have hp : ‖radialModeHeatPointFunctional ℓ hℓ n ht r‖ ≤ Real.sqrt Q := by
    refine (radialModeHeatPointFunctional ℓ hℓ n ht r).opNorm_le_bound (Real.sqrt_nonneg _) ?_
    intro u
    change ‖radialModeHeatBounded ℓ hℓ n ht u r‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hQ]
    have hh := radialModeHeat_centered_all_modes ℓ hℓ n ht u r
    simpa only [Q,div_mul_eq_mul_div] using hh
  have hn := (InnerProductSpace.toDual ℂ ↥RadialL2).symm.norm_map
    (radialModeHeatPointFunctional ℓ hℓ n ht r)
  have hs := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hp
  rw [Real.sq_sqrt hQ] at hs
  simpa only [radialModeHeatPointRiesz,hn] using hs

def radialMovingRieszCoefficient (t : ℝ) : ℝ := 2 * Real.exp 4 * radialMovingPointCoefficient t

theorem radialMovingRieszCoefficient_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ radialMovingRieszCoefficient t := by
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (radialMovingPointCoefficient_nonneg ht)

theorem radialModeHeatPointRiesz_moving_norm_sq (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ‖radialModeHeatPointRiesz ℓ hℓ n ht r‖ ^ 2 ≤
      radialMovingRieszCoefficient t * warp ℓ r ^ 2 / frequency n (1 / 2) ^ 2 := by
  have hh := radialModeHeatPointRiesz_centered_norm_sq ℓ hℓ n ht r
  have he : radialMovingPointCoefficient t /
      (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (|r| + 2) ^ 2)) =
      (2 * radialMovingPointCoefficient t * warp ℓ (|r| + 2) ^ 2) / frequency n (1 / 2) ^ 2 := by
    rw [div_div_eq_mul_div]
    ring
  rw [he] at hh
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (warp_moving_window_sq ℓ r)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (radialMovingPointCoefficient_nonneg ht))
  unfold radialMovingRieszCoefficient
  nlinarith only [hm]

end ArithCoh.Jorgenson.Degeneration.Spin
