module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSmallTimeConstants
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedGaussian

/-! An explicit integer-power small-time bound for the genuine original
full-cylinder Gaussian constant, independent of length and collar position. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

private theorem fractional_rpow_le_one_add {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.rpow x p ≤ 1 + x := by
  simp only [Real.rpow_eq_pow]
  by_cases h1 : 1 ≤ x
  · have hh : x ^ p ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hp1
    linarith
  · exact (Real.rpow_le_one hx (le_of_not_ge h1) hp).trans (by linarith)

def cylinderGaussianPolynomialConstant (W : ℝ) : ℝ :=
  (1 + Real.exp (1 / 2)) * (1 + radialMovingRieszPolynomialConstant * W ^ 2) * halfFrequencyThreeHalvesSum

theorem cylinderGaussianPolynomialConstant_nonneg (W : ℝ) : 0 ≤ cylinderGaussianPolynomialConstant W := by
  unfold cylinderGaussianPolynomialConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (by have hh := radialMovingRieszPolynomialConstant_nonneg; positivity)) halfFrequencyThreeHalvesSum_nonneg

theorem cylinderMovingGaussianConstant_small_time {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (W : ℝ) :
    cylinderMovingGaussianConstant W t ≤ cylinderGaussianPolynomialConstant W / t ^ 4 := by
  let A := Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹
  let B := radialMovingRieszCoefficient (t / 2) * W ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := mul_nonneg (radialMovingRieszCoefficient_nonneg (half_pos ht)) (sq_nonneg W)
  have hG : (Real.sqrt (4 * Real.pi * t))⁻¹ ≤ 1 / t := by
    simpa only [radialGaussianKernel_formula ht,sub_self,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
      using radialGaussianKernel_le_inv_time ht ht1 0 0
  have hAe : A ≤ Real.exp (1 / 2) / t := by
    have hh := mul_le_mul (Real.exp_le_exp.mpr (by linarith : t / 2 ≤ 1 / 2)) hG
      (by positivity : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹) (Real.exp_pos (1 / 2)).le
    simpa only [A,mul_one_div] using hh
  have hBe : B ≤ (radialMovingRieszPolynomialConstant * W ^ 2) / t ^ 3 := by
    have hh := mul_le_mul_of_nonneg_right (radialMovingRieszCoefficient_half_small_time ht ht1) (sq_nonneg W)
    simpa only [B,div_mul_eq_mul_div] using hh
  have h1 : 1 ≤ 1 / t := (one_le_div ht).mpr ht1
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have h13 : 1 ≤ 1 / t ^ 3 := (one_le_div (pow_pos ht 3)).mpr ht3
  have hAA : Real.rpow A (1 / 4) ≤ (1 + Real.exp (1 / 2)) / t := by
    apply (fractional_rpow_le_one_add hA (by norm_num) (by norm_num)).trans
    have hh := add_le_add h1 hAe
    simpa only [← add_div,one_add_one_eq_two] using hh
  have hBB : Real.rpow B (3 / 4) ≤ (1 + radialMovingRieszPolynomialConstant * W ^ 2) / t ^ 3 := by
    apply (fractional_rpow_le_one_add hB (by norm_num) (by norm_num)).trans
    have hh := add_le_add h13 hBe
    simpa only [← add_div] using hh
  change Real.rpow A (1 / 4) * Real.rpow B (3 / 4) * halfFrequencyThreeHalvesSum ≤ _
  calc
    _ ≤ ((1 + Real.exp (1 / 2)) / t) *
        ((1 + radialMovingRieszPolynomialConstant * W ^ 2) / t ^ 3) * halfFrequencyThreeHalvesSum := by
      apply mul_le_mul_of_nonneg_right _ halfFrequencyThreeHalvesSum_nonneg
      exact mul_le_mul hAA hBB (Real.rpow_nonneg hB _) (by positivity)
    _ = _ := by unfold cylinderGaussianPolynomialConstant; ring

theorem cylinderHeatKernelSeries_small_time_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {W : ℝ} (hW : 0 ≤ W) (p q : CylinderCoordinates)
    (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤
      (cylinderGaussianPolynomialConstant W / t ^ 4) * Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) :=
  (cylinderHeatKernelSeries_moving_gaussian ℓ hℓ ht hW p q hp hq).trans
    (mul_le_mul_of_nonneg_right (cylinderMovingGaussianConstant_small_time ht ht1 W) (Real.exp_pos _).le)

end ArithCoh.Jorgenson.Degeneration.Spin
