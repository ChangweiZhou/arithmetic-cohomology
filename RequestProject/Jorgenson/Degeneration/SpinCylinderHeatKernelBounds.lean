module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelSeries

/-! # Actual full angular kernel bounds, uniform in the pinching length -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def halfFrequencySquareSum : ℝ := ∑' n : ℤ, 1 / frequency n (1 / 2) ^ 2

theorem halfFrequencySquareSum_nonneg : 0 ≤ halfFrequencySquareSum :=
  tsum_nonneg (fun _ => div_nonneg zero_le_one (sq_nonneg _))

theorem cylinderHeatKernelSeries_window_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (p q : CylinderCoordinates) (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤ radialWindowKernelCoefficient ℓ m t * halfFrequencySquareSum := by
  have hs := summable_half_frequency_inv_sq.mul_left (radialWindowKernelCoefficient ℓ m t)
  have hh (n : ℤ) : ‖cylinderHeatKernelMode ℓ hℓ n ht p q‖ ≤
      radialWindowKernelCoefficient ℓ m t * (1 / frequency n (1 / 2) ^ 2) := by
    rw [cylinderHeatKernelMode_norm]
    simpa only [div_eq_mul_inv,one_mul] using spinRadialCanonicalKernel_window_bound ℓ hℓ n ht m hp hq
  have hb := tsum_of_norm_bounded hs.hasSum hh
  simpa only [cylinderHeatKernelSeries,tsum_mul_left,halfFrequencySquareSum] using hb

def cylinderHeatWindowBound (m : ℕ) (t : ℝ) : ℝ :=
  2 * Real.cosh (2 * radialScale m) ^ 2 * radialWindowPointCoefficient m (t / 2) * halfFrequencySquareSum

theorem cylinderHeatWindowBound_nonneg (m : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ cylinderHeatWindowBound m t := by
  have hc := radialWindowPointCoefficient_nonneg m (half_pos ht)
  have hs := halfFrequencySquareSum_nonneg
  unfold cylinderHeatWindowBound
  positivity

/-- The actual ALL-mode coefficient kernel has an ℓ² local bound with a
produced constant independent of ℓ. No sharp off-diagonal Gaussian claim. -/
theorem cylinderHeatKernelSeries_length_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (p q : CylinderCoordinates) (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤ ℓ ^ 2 * cylinderHeatWindowBound m t := by
  have hh := cylinderHeatKernelSeries_window_bound ℓ hℓ ht m p q hp hq
  have he : radialWindowKernelCoefficient ℓ m t * halfFrequencySquareSum =
      ℓ ^ 2 * cylinderHeatWindowBound m t := by
    unfold radialWindowKernelCoefficient cylinderHeatWindowBound warp
    ring
  rwa [he] at hh

end ArithCoh.Jorgenson.Degeneration.Spin
