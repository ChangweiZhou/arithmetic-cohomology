module
public import RequestProject.Jorgenson.Degeneration.SpinRadialOriginalGaussianGlobal
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelSeries

/-! Gaussian/frequency interpolation with a summable actual half-mode majorant.
This prepares summation of the original mode kernels without discarding their
radial off-diagonal Gaussian factor. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem nonneg_gaussian_frequency_interpolation {u a b : ℝ} (hu : 0 ≤ u)
    (ha : u ≤ a) (hb : u ≤ b) :
    u ≤ Real.rpow a (1 / 4) * Real.rpow b (3 / 4) := by
  have he : u = Real.rpow u (1 / 4) * Real.rpow u (3 / 4) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add' hu (by norm_num : (1 / 4 : ℝ) + 3 / 4 ≠ 0)]
    norm_num
  rw [he]
  exact mul_le_mul (Real.rpow_le_rpow hu ha (by norm_num))
    (Real.rpow_le_rpow hu hb (by norm_num)) (Real.rpow_nonneg hu (3 / 4)) (Real.rpow_nonneg (hu.trans ha) (1 / 4))

theorem summable_half_frequency_inv_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => 1 / Real.rpow |frequency n (1 / 2)| p) := by
  have hs : Summable (fun n : ℤ => 1 / Real.rpow |(n : ℝ) + 1 / 2| p) :=
    (Real.summable_one_div_int_add_rpow (1 / 2) p).mpr hp
  have hh := hs.mul_left (1 / Real.rpow (2 * Real.pi) p)
  apply hh.congr
  intro n
  simp only [Real.rpow_eq_pow,frequency,abs_mul,abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (abs_nonneg _),one_div_mul_one_div]

def halfFrequencyThreeHalvesSum : ℝ := ∑' n : ℤ, 1 / Real.rpow |frequency n (1 / 2)| (3 / 2)

theorem halfFrequencyThreeHalvesSum_nonneg : 0 ≤ halfFrequencyThreeHalvesSum :=
  tsum_nonneg (fun n => one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg (frequency n (1 / 2))) _))

theorem radialGaussianFrequency_majorant (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (m : ℕ) {r s : ℝ}
    (hr : |r| ≤ radialScale m) (hs : |s| ≤ radialScale m) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht r s‖ ≤
      Real.rpow (Real.exp (t / 2) * radialGaussianKernel t r s) (1 / 4) *
        Real.rpow (radialWindowKernelCoefficient ℓ m t) (3 / 4) /
          Real.rpow |frequency n (1 / 2)| (3 / 2) := by
  have hB : 0 ≤ radialWindowKernelCoefficient ℓ m t := by
    dsimp only [radialWindowKernelCoefficient]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (radialWindowPointCoefficient_nonneg m (half_pos ht))
  have hh := nonneg_gaussian_frequency_interpolation
    (norm_nonneg (spinRadialCanonicalKernel ℓ hℓ n ht r s))
    (spinRadialCanonicalKernel_uniform_gaussian_all_time ℓ hℓ n ht r s)
    (spinRadialCanonicalKernel_window_bound ℓ hℓ n ht m hr hs)
  have he : (frequency n (1 / 2) ^ 2) ^ (3 / 4 : ℝ) =
      |frequency n (1 / 2)| ^ (3 / 2 : ℝ) := by
    rw [← sq_abs (frequency n (1 / 2)),← Real.rpow_two]
    rw [← Real.rpow_mul (abs_nonneg _)]
    norm_num
  simp only [Real.rpow_eq_pow] at hh ⊢
  rw [Real.div_rpow hB (sq_nonneg _) (3 / 4),he] at hh
  simpa only [mul_div_assoc] using hh

end ArithCoh.Jorgenson.Degeneration.Spin
