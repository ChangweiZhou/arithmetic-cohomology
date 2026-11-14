module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderRadialGaussianBound

/-! Explicit length dependence in the original all-mode radial Gaussian bound.
The receiving radial window and time determine the remaining constant. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def cylinderGaussianWindowBase (m : ℕ) (t : ℝ) : ℝ :=
  2 * Real.cosh (2 * radialScale m) ^ 2 * radialWindowPointCoefficient m (t / 2)

def cylinderGaussianWindowConstant (m : ℕ) (t : ℝ) : ℝ :=
  Real.rpow (Real.exp (t / 2) * (Real.sqrt (4 * Real.pi * t))⁻¹) (1 / 4) *
    Real.rpow (cylinderGaussianWindowBase m t) (3 / 4) * halfFrequencyThreeHalvesSum

theorem cylinderGaussianWindowBase_nonneg (m : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ cylinderGaussianWindowBase m t := by
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (radialWindowPointCoefficient_nonneg m (half_pos ht))

theorem cylinderRadialGaussianCoefficient_length_factor (ℓ : ℝ) (m : ℕ)
    {t : ℝ} (ht : 0 < t) :
    cylinderRadialGaussianCoefficient ℓ m t =
      Real.rpow |ℓ| (3 / 2) * cylinderGaussianWindowConstant m t := by
  have hB : radialWindowKernelCoefficient ℓ m t = ℓ ^ 2 * cylinderGaussianWindowBase m t := by
    unfold radialWindowKernelCoefficient cylinderGaussianWindowBase warp
    ring
  have he : (ℓ ^ 2) ^ (3 / 4 : ℝ) = |ℓ| ^ (3 / 2 : ℝ) := by
    rw [← sq_abs ℓ,← Real.rpow_two,← Real.rpow_mul (abs_nonneg ℓ)]
    norm_num
  unfold cylinderRadialGaussianCoefficient cylinderGaussianWindowConstant
  simp only [Real.rpow_eq_pow]
  rw [hB,Real.mul_rpow (sq_nonneg ℓ) (cylinderGaussianWindowBase_nonneg m ht),he]
  ring

theorem cylinderHeatKernelSeries_uniform_radial_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (p q : CylinderCoordinates)
    (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤
      Real.rpow |ℓ| (3 / 2) * cylinderGaussianWindowConstant m t *
        Real.exp (-(q.1 - p.1) ^ 2 / (16 * t)) := by
  rw [← cylinderRadialGaussianCoefficient_length_factor ℓ m ht]
  exact cylinderHeatKernelSeries_radial_gaussian ℓ hℓ ht m p q hp hq

theorem physicalCylinderHeatKernel_uniform_radial_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (m : ℕ) (p q : CylinderCoordinates)
    (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤
      (Real.rpow |ℓ| (3 / 2) * cylinderGaussianWindowConstant m t *
        Real.exp (-(q.1 - p.1) ^ 2 / (16 * t))) / (2 * Real.pi) := by
  rw [← cylinderRadialGaussianCoefficient_length_factor ℓ m ht]
  exact physicalCylinderHeatKernel_radial_gaussian ℓ hℓ ht m p q hp hq

end ArithCoh.Jorgenson.Degeneration.Spin
