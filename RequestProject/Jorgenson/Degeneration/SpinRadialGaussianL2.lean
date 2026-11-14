module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianPDE
public import RequestProject.Jorgenson.Degeneration.SpinRadialSmoothLaplacian

/-! # Genuine L² Gaussian columns and their polynomial derivatives -/
@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialPolynomialGaussian_memLp (b x : ℝ) (hb : 0 < b) (n : ℕ) :
    MemLp (fun r : ℝ => (r - x) ^ n * Real.exp (-b * (r - x) ^ 2)) 2 volume := by
  have hc : Continuous (fun r : ℝ => (r - x) ^ n * Real.exp (-b * (r - x) ^ 2)) := by
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have hh := (integrable_rpow_mul_exp_neg_mul_sq (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
    (s := (2 * n : ℕ)) (by have hn := Nat.cast_nonneg (α := ℝ) (2 * n); linarith)).comp_sub_right x
  convert hh using 1
  funext r
  rw [Real.rpow_natCast]
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 1
  · ring
  · congr 1
    ring

theorem radialGaussianKernel_contDiff (t x : ℝ) :
    ContDiff ℝ ∞ (radialGaussianKernel t x) := by
  unfold radialGaussianKernel ProbabilityTheory.gaussianPDFReal
  fun_prop

theorem radialGaussianKernel_memLp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (radialGaussianKernel t x) 2 volume := by
  have hh := (radialPolynomialGaussian_memLp (1 / (4 * t)) x (by positivity) 0).const_smul
    (Real.sqrt (4 * Real.pi * t))⁻¹
  convert hh using 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, pow_zero, one_mul]
  rw [radialGaussianKernel_formula ht]
  congr 2
  field_simp


theorem radialGaussianKernel_deriv_memLp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (deriv (radialGaussianKernel t x)) 2 volume := by
  have hh := (radialPolynomialGaussian_memLp (1 / (4 * t)) x (by positivity) 1).const_smul
    (-(Real.sqrt (4 * Real.pi * t))⁻¹ / (2 * t))
  convert hh using 1
  funext r
  rw [(radialGaussianKernel_spatial_hasDerivAt ht x r).deriv, radialGaussianKernel_formula ht]
  simp only [Pi.smul_apply, smul_eq_mul, pow_one]
  have he : -(r - x) ^ 2 / (4 * t) = -(1 / (4 * t)) * (r - x) ^ 2 := by ring
  rw [he]
  ring

theorem radialGaussianKernel_second_memLp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (deriv (deriv (radialGaussianKernel t x))) 2 volume := by
  let c := (Real.sqrt (4 * Real.pi * t))⁻¹
  have hh := ((radialPolynomialGaussian_memLp (1 / (4 * t)) x (by positivity) 2).const_smul
    (c / (4 * t ^ 2))).sub
    ((radialPolynomialGaussian_memLp (1 / (4 * t)) x (by positivity) 0).const_smul
      (c / (2 * t)))
  convert hh using 1
  funext r
  rw [(radialGaussianKernel_second_hasDerivAt ht x r).deriv, radialGaussianKernel_formula ht]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_zero, one_mul]
  have he : -(r - x) ^ 2 / (4 * t) = -(1 / (4 * t)) * (r - x) ^ 2 := by ring
  rw [he]
  dsimp [c]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
