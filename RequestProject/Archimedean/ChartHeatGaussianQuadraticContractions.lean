module

public import RequestProject.Archimedean.ChartHeatGaussianWeightedMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual Gaussian contractions of arbitrary complex quadratic coordinate
polynomials. The cross term vanishes by conjugation, and the two diagonal
terms are the checked weighted coordinate moments. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

def chartHeatQuadraticCoordinatePolynomial (cxx cxy cyy : ℂ) (z : ℂ) : ℂ :=
  cxx * (z.re : ℂ) ^ 2 + cxy * (z.re : ℂ) * (z.im : ℂ) + cyy * (z.im : ℂ) ^ 2

theorem chartHeatQuadraticCoordinatePolynomial_weighted (cxx cxy cyy : ℂ)
    (a : ℝ) (n : ℕ) (z : ℂ) :
    chartHeatQuadraticCoordinatePolynomial cxx cxy cyy z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) =
      cxx * ((z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) +
      cxy * ((z.re * z.im * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) +
      cyy * ((z.im ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  unfold chartHeatQuadraticCoordinatePolynomial
  push_cast
  ring

theorem integrable_chartHeatGaussian_quadratic_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (cxx cxy cyy : ℂ) :
    Integrable (fun z : ℂ => chartHeatQuadraticCoordinatePolynomial cxx cxy cyy z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) := by
  simp_rw [chartHeatQuadraticCoordinatePolynomial_weighted]
  exact (((integrable_chartHeatGaussian_re_sq_weighted ha n).ofReal.const_mul cxx).add
    ((integrable_chartHeatGaussian_re_mul_im_weighted ha n).ofReal.const_mul cxy)).add
      ((integrable_chartHeatGaussian_im_sq_weighted ha n).ofReal.const_mul cyy)

theorem integral_chartHeatGaussian_quadratic_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (cxx cxy cyy : ℂ) :
    (∫ z : ℂ, chartHeatQuadraticCoordinatePolynomial cxx cxy cyy z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) =
      ((Real.pi * ((n + 1).factorial : ℝ) / (2 * a ^ (n + 2)) : ℝ) : ℂ) *
        (cxx + cyy) := by
  have hr : Integrable (fun z : ℂ =>
      cxx * ((z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) :=
    (integrable_chartHeatGaussian_re_sq_weighted ha n).ofReal.const_mul cxx
  have hm : Integrable (fun z : ℂ =>
      cxy * ((z.re * z.im * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) :=
    (integrable_chartHeatGaussian_re_mul_im_weighted ha n).ofReal.const_mul cxy
  have hi : Integrable (fun z : ℂ =>
      cyy * ((z.im ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) :=
    (integrable_chartHeatGaussian_im_sq_weighted ha n).ofReal.const_mul cyy
  have hrm : Integrable (fun z : ℂ =>
      cxx * ((z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) +
      cxy * ((z.re * z.im * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) :=
    hr.add hm
  have hsplit := integral_add hrm hi
  simp_rw [chartHeatQuadraticCoordinatePolynomial_weighted]
  calc
    _ = (∫ z : ℂ,
        cxx * ((z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) +
        cxy * ((z.re * z.im * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) +
        ∫ z : ℂ,
          cyy * ((z.im ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) :=
      hsplit
    _ = ((∫ z : ℂ,
        cxx * ((z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) +
        ∫ z : ℂ,
          cxy * ((z.re * z.im * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) +
        ∫ z : ℂ,
          cyy * ((z.im ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      congr 1
      exact integral_add hr hm
    _ = _ := by
      simp only [integral_const_mul, integral_complex_ofReal,
        integral_chartHeatGaussian_re_sq_weighted ha n,
        integral_chartHeatGaussian_im_sq_weighted ha n,
        integral_chartHeatGaussian_re_mul_im_weighted a n, Complex.ofReal_zero,
        mul_zero, add_zero]
      ring

theorem chartHeat_realLinear_coordinate_expansion (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := by rw [← hz]
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      simp only [Complex.real_smul]

theorem chartHeat_realLinear_product_coordinate_expansion
    (L M : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z * M z = chartHeatQuadraticCoordinatePolynomial
      (L 1 * M 1) (L 1 * M Complex.I + L Complex.I * M 1)
      (L Complex.I * M Complex.I) z := by
  rw [chartHeat_realLinear_coordinate_expansion L z,
    chartHeat_realLinear_coordinate_expansion M z]
  unfold chartHeatQuadraticCoordinatePolynomial
  ring

theorem integrable_chartHeatGaussian_linear_product_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (L M : ℂ →L[ℝ] ℂ) :
    Integrable (fun z : ℂ => (L z * M z) *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) := by
  apply (integrable_chartHeatGaussian_quadratic_weighted ha n
    (L 1 * M 1) (L 1 * M Complex.I + L Complex.I * M 1)
    (L Complex.I * M Complex.I)).congr
  filter_upwards [] with z
  rw [chartHeat_realLinear_product_coordinate_expansion L M z]

theorem integral_chartHeatGaussian_linear_product_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (L M : ℂ →L[ℝ] ℂ) :
    (∫ z : ℂ, (L z * M z) *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) =
      ((Real.pi * ((n + 1).factorial : ℝ) / (2 * a ^ (n + 2)) : ℝ) : ℂ) *
        (L 1 * M 1 + L Complex.I * M Complex.I) := by
  calc
    _ = ∫ z : ℂ, chartHeatQuadraticCoordinatePolynomial
        (L 1 * M 1) (L 1 * M Complex.I + L Complex.I * M 1)
        (L Complex.I * M Complex.I) z *
        ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [chartHeat_realLinear_product_coordinate_expansion L M z]
    _ = _ := integral_chartHeatGaussian_quadratic_weighted ha n _ _ _

theorem chartHeat_realBilinear_coordinate_expansion
    (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (z : ℂ) :
    B z z = chartHeatQuadraticCoordinatePolynomial
      (B 1 1) (B 1 Complex.I + B Complex.I 1) (B Complex.I Complex.I) z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have houter : B z z = (z.re : ℂ) * B 1 z + (z.im : ℂ) * B Complex.I z := by
    calc
      B z z = B (z.re • (1 : ℂ) + z.im • Complex.I) z := by rw [← hz]
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          Complex.real_smul]
  rw [houter, chartHeat_realLinear_coordinate_expansion (B 1) z,
    chartHeat_realLinear_coordinate_expansion (B Complex.I) z]
  unfold chartHeatQuadraticCoordinatePolynomial
  ring

theorem integrable_chartHeatGaussian_bilinear_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :
    Integrable (fun z : ℂ => B z z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) := by
  apply (integrable_chartHeatGaussian_quadratic_weighted ha n
    (B 1 1) (B 1 Complex.I + B Complex.I 1) (B Complex.I Complex.I)).congr
  filter_upwards [] with z
  rw [chartHeat_realBilinear_coordinate_expansion B z]

theorem integral_chartHeatGaussian_bilinear_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) :
    (∫ z : ℂ, B z z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) =
      ((Real.pi * ((n + 1).factorial : ℝ) / (2 * a ^ (n + 2)) : ℝ) : ℂ) *
        (B 1 1 + B Complex.I Complex.I) := by
  calc
    _ = ∫ z : ℂ, chartHeatQuadraticCoordinatePolynomial
        (B 1 1) (B 1 Complex.I + B Complex.I 1) (B Complex.I Complex.I) z *
        ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [chartHeat_realBilinear_coordinate_expansion B z]
    _ = _ := integral_chartHeatGaussian_quadratic_weighted ha n _ _ _

end ArithCoh.Archimedean
