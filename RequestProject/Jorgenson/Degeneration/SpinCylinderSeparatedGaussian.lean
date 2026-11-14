module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderMovingGaussianBound

/-! Original cylinder heat between radially separated bounded-warp regions.
These are the geometric support conditions of the collar gluing remainder. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem cylinderHeatKernelSeries_separated_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (p q : CylinderCoordinates)
    (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W) (hsep : d ≤ |q.1 - p.1|) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤
      cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t)) := by
  have hs : d ^ 2 ≤ (q.1 - p.1) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hd (abs_nonneg _)).mpr hsep
  have he : Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) ≤ Real.exp (-d ^ 2 / (16 * t)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hs) (by positivity))
  exact (cylinderHeatKernelSeries_moving_gaussian ℓ hℓ ht hW p q hp hq).trans
    (mul_le_mul_of_nonneg_left he (cylinderMovingGaussianConstant_nonneg W ht))

theorem physicalCylinderHeatKernel_separated_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (p q : CylinderCoordinates)
    (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W) (hsep : d ≤ |q.1 - p.1|) :
    ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤
      (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) / (2 * Real.pi) := by
  rw [physicalCylinderHeatKernel,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  exact div_le_div_of_nonneg_right (cylinderHeatKernelSeries_separated_gaussian ℓ hℓ ht hW hd p q hp hq hsep)
    (mul_pos (by norm_num) Real.pi_pos).le

end ArithCoh.Jorgenson.Degeneration.Spin
