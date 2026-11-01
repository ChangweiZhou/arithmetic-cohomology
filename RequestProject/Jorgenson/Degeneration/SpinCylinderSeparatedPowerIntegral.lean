module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedSmallTime
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalSquareNormalization

/-! Explicit fourth-order small-time bounds for the actual original physical
heat square block between separated finite collar strips. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem cylinderSeparatedPowerConstant_nonneg (W d : ℝ) : 0 ≤ cylinderSeparatedPowerConstant W d :=
  mul_nonneg (cylinderGaussianPolynomialConstant_nonneg W) (div_nonneg (by norm_num) (by positivity))

theorem cylinderSeparatedGaussianConstant_small_time {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (W : ℝ) {d : ℝ} (hd : 0 < d) :
    cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t)) ≤
      cylinderSeparatedPowerConstant W d * t ^ 2 := by
  have hc := cylinderMovingGaussianConstant_small_time ht ht1 W
  have htail := inverse_fourth_exp_neg_div_le_square (div_pos (sq_pos_of_pos hd) (by norm_num : (0 : ℝ) < 16)) ht
  have he : -(d ^ 2 / 16) / t = -d ^ 2 / (16 * t) := by ring
  rw [he] at htail
  calc
    _ ≤ (cylinderGaussianPolynomialConstant W / t ^ 4) * Real.exp (-d ^ 2 / (16 * t)) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = cylinderGaussianPolynomialConstant W * ((1 / t ^ 4) * Real.exp (-d ^ 2 / (16 * t))) := by ring
    _ ≤ cylinderGaussianPolynomialConstant W * ((720 / (d ^ 2 / 16) ^ 6) * t ^ 2) :=
      mul_le_mul_of_nonneg_left htail (cylinderGaussianPolynomialConstant_nonneg W)
    _ = _ := by unfold cylinderSeparatedPowerConstant; ring

theorem physicalCylinderHeatKernel_separated_fourth_power_integral (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 < d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |warp ℓ s| ≤ W) :
    (∫ p in cylinderRadialSlab a b, ∫ q in cylinderRadialSlab c e,
      ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2 ∂physicalCylinderMeasure ∂physicalCylinderMeasure) ≤
      ((b - a) * (e - c) * cylinderSeparatedPowerConstant W d ^ 2) * t ^ 4 := by
  have hi := physicalCylinderHeatKernel_separated_square_integral_bound ℓ hℓ ht hW hd.le hab hce hgap hA hB
  have hs := (sq_le_sq₀ (mul_nonneg (cylinderMovingGaussianConstant_nonneg W ht) (Real.exp_pos _).le)
    (mul_nonneg (cylinderSeparatedPowerConstant_nonneg W d) (sq_nonneg t))).mpr
      (cylinderSeparatedGaussianConstant_small_time ht ht1 W hd)
  calc
    _ ≤ (b - a) * (e - c) * (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) ^ 2 := hi
    _ ≤ (b - a) * (e - c) * (cylinderSeparatedPowerConstant W d * t ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hce))
    _ = _ := by ring

end ArithCoh.Jorgenson.Degeneration.Spin
