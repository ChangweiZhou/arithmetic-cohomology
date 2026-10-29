module
public import RequestProject.Jorgenson.Degeneration.SpinRadialWindowCutoff
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernel

/-! # Unconditional summable mode majorants for the actual native radial kernel -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialWindowPointCoefficient (m : ℕ) (t : ℝ) : ℝ :=
  radialCutoffPointConstant (radialWindowCutoff m) t + 6 + 4 * (Real.exp (-1) / t)

theorem radialWindowPointCoefficient_nonneg (m : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ radialWindowPointCoefficient m t := by
  have hh := radialCutoffPointConstant_nonneg (radialWindowCutoff m) ht
  unfold radialWindowPointCoefficient
  positivity

theorem radialModeAngularBarrier_pos (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (R : ℝ) :
    0 < frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2) :=
  div_pos ((sq_pos_of_pos Real.pi_pos).trans_le (half_frequency_sq n))
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hℓ (Real.cosh_pos R).ne')))

/-- Covers ALL actual half-modes: the low modes use the already proved coarse
uniform estimate, while the high modes use the produced Caccioppoli cutoff. -/
theorem radialModeHeat_window_point_all_modes (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (u : RadialL2) {r : ℝ} (hr : |r| ≤ radialScale m) :
    ‖radialModeHeatBounded ℓ hℓ n ht u r‖ ^ 2 ≤
      (radialWindowPointCoefficient m t * ‖u‖ ^ 2) /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2)) := by
  let a := frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2)
  have ha : 0 < a := radialModeAngularBarrier_pos ℓ hℓ n _
  have hc := radialCutoffPointConstant_nonneg (radialWindowCutoff m) ht
  by_cases hm : 1 ≤ a
  · have hh := radialModeHeat_window_point_decay ℓ hℓ n ht m hm u hr
    apply hh.trans
    apply (div_le_div_iff_of_pos_right ha).mpr
    have hq : 0 ≤ 6 + 4 * (Real.exp (-1) / t) := by positivity
    dsimp only [radialWindowPointCoefficient]
    nlinarith [mul_nonneg hq (sq_nonneg ‖u‖)]
  · have hh := radialModeHeatBounded_point_sq ℓ hℓ n ht u r
    have hs : a ≤ 1 := (lt_of_not_ge hm).le
    have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖radialModeHeatBounded ℓ hℓ n ht u r‖)
    apply (le_div_iff₀ ha).mpr
    dsimp only [radialWindowPointCoefficient]
    nlinarith [mul_nonneg hc (sq_nonneg ‖u‖)]

theorem radialModeHeatPointRiesz_window_norm_sq (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (m : ℕ) {r : ℝ} (hr : |r| ≤ radialScale m) :
    ‖radialModeHeatPointRiesz ℓ hℓ n ht r‖ ^ 2 ≤
      radialWindowPointCoefficient m t /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2)) := by
  let Q := radialWindowPointCoefficient m t /
    (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2))
  have hQ : 0 ≤ Q := div_nonneg (radialWindowPointCoefficient_nonneg m ht)
    (radialModeAngularBarrier_pos ℓ hℓ n _).le
  have hp : ‖radialModeHeatPointFunctional ℓ hℓ n ht r‖ ≤ Real.sqrt Q := by
    refine (radialModeHeatPointFunctional ℓ hℓ n ht r).opNorm_le_bound (Real.sqrt_nonneg _) ?_
    intro u
    change ‖radialModeHeatBounded ℓ hℓ n ht u r‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hQ]
    have hh := radialModeHeat_window_point_all_modes ℓ hℓ n ht m u hr
    simpa only [Q,div_mul_eq_mul_div] using hh
  have hn := (InnerProductSpace.toDual ℂ ↥RadialL2).symm.norm_map
    (radialModeHeatPointFunctional ℓ hℓ n ht r)
  have hs := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hp
  rw [Real.sq_sqrt hQ] at hs
  simpa only [radialModeHeatPointRiesz,hn] using hs

def radialWindowKernelCoefficient (ℓ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (2 * warp ℓ (2 * radialScale m) ^ 2) * radialWindowPointCoefficient m (t / 2)

theorem spinRadialCanonicalKernel_window_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (m : ℕ) {r s : ℝ}
    (hr : |r| ≤ radialScale m) (hs : |s| ≤ radialScale m) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht r s‖ ≤
      radialWindowKernelCoefficient ℓ m t / frequency n (1 / 2) ^ 2 := by
  have hx := radialModeHeatPointRiesz_window_norm_sq ℓ hℓ n (half_pos ht) m hr
  have hy := radialModeHeatPointRiesz_window_norm_sq ℓ hℓ n (half_pos ht) m hs
  have hh := norm_inner_le_norm (𝕜 := ℂ)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) r)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) s)
  have he : radialWindowPointCoefficient m (t / 2) /
      (frequency n (1 / 2) ^ 2 / (2 * warp ℓ (2 * radialScale m) ^ 2)) =
      radialWindowKernelCoefficient ℓ m t / frequency n (1 / 2) ^ 2 := by
    unfold radialWindowKernelCoefficient
    rw [div_div_eq_mul_div]
    ring
  rw [he] at hx hy
  change ‖inner ℂ _ _‖ ≤ _
  nlinarith [sq_nonneg (‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) r‖ -
    ‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) s‖)]

end ArithCoh.Jorgenson.Degeneration.Spin
