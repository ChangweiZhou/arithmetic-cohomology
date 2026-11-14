module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderGaussianInterpolation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalKernelBounds

/-! Actual all-angular-mode cylinder spin kernel radial off-diagonal decay.
The coefficient below is explicit. It is a radial-window estimate, not a
claim of a full intrinsic hyperbolic-distance Gaussian bound. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def cylinderRadialGaussianCoefficient (ℓ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.rpow (Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (1 / 4) *
    Real.rpow (radialWindowKernelCoefficient ℓ m t) (3 / 4) * halfFrequencyThreeHalvesSum

theorem cylinderHeatKernelSeries_gaussian_interpolated (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (p q : CylinderCoordinates)
    (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤
      Real.rpow (Real.exp (t / 2) * radialGaussianKernel t p.1 q.1) (1 / 4) *
        Real.rpow (radialWindowKernelCoefficient ℓ m t) (3 / 4) * halfFrequencyThreeHalvesSum := by
  let C := Real.rpow (Real.exp (t / 2) * radialGaussianKernel t p.1 q.1) (1 / 4) *
    Real.rpow (radialWindowKernelCoefficient ℓ m t) (3 / 4)
  have hs := (summable_half_frequency_inv_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
  have hh (n : ℤ) : ‖cylinderHeatKernelMode ℓ hℓ n ht p q‖ ≤
      C * (1 / Real.rpow |frequency n (1 / 2)| (3 / 2)) := by
    rw [cylinderHeatKernelMode_norm]
    simpa only [C,mul_one_div] using radialGaussianFrequency_majorant ℓ hℓ n ht m hp hq
  have hb := tsum_of_norm_bounded hs.hasSum hh
  simpa only [cylinderHeatKernelSeries,tsum_mul_left,halfFrequencyThreeHalvesSum,C] using hb

theorem cylinderHeatKernelSeries_radial_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (p q : CylinderCoordinates)
    (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤ cylinderRadialGaussianCoefficient ℓ m t *
      Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) := by
  have hh := cylinderHeatKernelSeries_gaussian_interpolated ℓ hℓ ht m p q hp hq
  have he : Real.rpow (Real.exp (t / 2) * radialGaussianKernel t p.1 q.1) (1 / 4) =
      Real.rpow (Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (1 / 4) *
        Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) := by
    simp only [Real.rpow_eq_pow]
    rw [radialGaussianKernel_formula ht,← mul_assoc,
      Real.mul_rpow (by positivity : 0 ≤ Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (Real.exp_pos _).le,
      ← Real.exp_mul]
    congr 2
    ring
  rw [he] at hh
  unfold cylinderRadialGaussianCoefficient
  convert hh using 1 <;> ring

theorem physicalCylinderHeatKernel_radial_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (p q : CylinderCoordinates)
    (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤
      (cylinderRadialGaussianCoefficient ℓ m t * Real.exp (-(q.1 - p.1) ^ 2 / (16 * t))) / (2 * Real.pi) := by
  rw [physicalCylinderHeatKernel,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  exact div_le_div_of_nonneg_right (cylinderHeatKernelSeries_radial_gaussian ℓ hℓ ht m p q hp hq)
    (mul_pos (by norm_num) Real.pi_pos).le

end ArithCoh.Jorgenson.Degeneration.Spin
