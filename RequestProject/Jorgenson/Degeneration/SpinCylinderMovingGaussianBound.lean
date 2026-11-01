module
public import RequestProject.Jorgenson.Degeneration.SpinRadialMovingKernelEstimate
public import RequestProject.Jorgenson.Degeneration.SpinCylinderGaussianInterpolation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalKernelBounds

/-! Uniform original cylinder radial Gaussian estimates on bounded-warp
regions, including collar points whose radial coordinates move with length. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def cylinderMovingGaussianConstant (W t : ℝ) : ℝ :=
  Real.rpow (Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (1 / 4) *
    Real.rpow (radialMovingRieszCoefficient (t / 2) * W ^ 2) (3 / 4) * halfFrequencyThreeHalvesSum

theorem cylinderMovingGaussianConstant_nonneg (W : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ cylinderMovingGaussianConstant W t := by
  unfold cylinderMovingGaussianConstant
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (mul_nonneg (radialMovingRieszCoefficient_nonneg (half_pos ht)) (sq_nonneg W)) _))
      halfFrequencyThreeHalvesSum_nonneg

theorem spinRadialCanonicalKernel_bounded_warp_frequency (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {W r s : ℝ} (hW : 0 ≤ W)
    (hr : |warp ℓ r| ≤ W) (hs : |warp ℓ s| ≤ W) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht r s‖ ≤
      radialMovingRieszCoefficient (t / 2) * W ^ 2 / frequency n (1 / 2) ^ 2 := by
  apply (spinRadialCanonicalKernel_moving_frequency_bound ℓ hℓ n ht r s).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (radialMovingRieszCoefficient_nonneg (half_pos ht))
  rw [abs_mul,pow_two]
  exact mul_le_mul hr hs (abs_nonneg _) hW

theorem spinRadialCanonicalKernel_bounded_warp_interpolation (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {W r s : ℝ} (hW : 0 ≤ W)
    (hr : |warp ℓ r| ≤ W) (hs : |warp ℓ s| ≤ W) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht r s‖ ≤
      Real.rpow (Real.exp (t / 2) * radialGaussianKernel t r s) (1 / 4) *
        Real.rpow (radialMovingRieszCoefficient (t / 2) * W ^ 2) (3 / 4) /
          Real.rpow |frequency n (1 / 2)| (3 / 2) := by
  have hB := mul_nonneg (radialMovingRieszCoefficient_nonneg (half_pos ht)) (sq_nonneg W)
  have hh := nonneg_gaussian_frequency_interpolation (norm_nonneg (spinRadialCanonicalKernel ℓ hℓ n ht r s))
    (spinRadialCanonicalKernel_uniform_gaussian_all_time ℓ hℓ n ht r s)
    (spinRadialCanonicalKernel_bounded_warp_frequency ℓ hℓ n ht hW hr hs)
  have he : (frequency n (1 / 2) ^ 2) ^ (3 / 4 : ℝ) = |frequency n (1 / 2)| ^ (3 / 2 : ℝ) := by
    rw [← sq_abs (frequency n (1 / 2)),← Real.rpow_two,← Real.rpow_mul (abs_nonneg _)]
    norm_num
  simp only [Real.rpow_eq_pow] at hh ⊢
  rw [Real.div_rpow hB (sq_nonneg _) (3 / 4),he] at hh
  simpa only [mul_div_assoc] using hh

theorem cylinderHeatKernelSeries_moving_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W : ℝ} (hW : 0 ≤ W) (p q : CylinderCoordinates)
    (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤ cylinderMovingGaussianConstant W t *
      Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) := by
  let C := Real.rpow (Real.exp (t / 2) * radialGaussianKernel t p.1 q.1) (1 / 4) *
    Real.rpow (radialMovingRieszCoefficient (t / 2) * W ^ 2) (3 / 4)
  have hs := (summable_half_frequency_inv_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
  have hh (n : ℤ) : ‖cylinderHeatKernelMode ℓ hℓ n ht p q‖ ≤ C * (1 / Real.rpow |frequency n (1 / 2)| (3 / 2)) := by
    rw [cylinderHeatKernelMode_norm]
    simpa only [C,mul_one_div] using spinRadialCanonicalKernel_bounded_warp_interpolation ℓ hℓ n ht hW hp hq
  have hb := tsum_of_norm_bounded hs.hasSum hh
  have he : Real.rpow (Real.exp (t / 2) * radialGaussianKernel t p.1 q.1) (1 / 4) =
      Real.rpow (Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (1 / 4) *
        Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) := by
    simp only [Real.rpow_eq_pow]
    rw [radialGaussianKernel_formula ht,← mul_assoc,
      Real.mul_rpow (by positivity : 0 ≤ Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (Real.exp_pos _).le,
      ← Real.exp_mul]
    congr 2
    ring
  simp only [cylinderHeatKernelSeries,tsum_mul_left,halfFrequencyThreeHalvesSum,C] at hb
  rw [he] at hb
  unfold cylinderMovingGaussianConstant halfFrequencyThreeHalvesSum
  convert hb using 1 <;> ring

theorem physicalCylinderHeatKernel_moving_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W : ℝ} (hW : 0 ≤ W) (p q : CylinderCoordinates)
    (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W) :
    ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤
      (cylinderMovingGaussianConstant W t * Real.exp (-(q.1 - p.1) ^ 2 / (16 * t))) / (2 * Real.pi) := by
  rw [physicalCylinderHeatKernel,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  exact div_le_div_of_nonneg_right (cylinderHeatKernelSeries_moving_gaussian ℓ hℓ ht hW p q hp hq)
    (mul_pos (by norm_num) Real.pi_pos).le

end ArithCoh.Jorgenson.Degeneration.Spin
