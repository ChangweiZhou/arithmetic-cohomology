module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianEvolution
public import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! # The literal Gaussian integrals compose by addition of variances -/
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal BoundedContinuousFunction
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussian_integral_measure {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ → ℂ) :
    (∫ y, (radialGaussianKernel t x y : ℂ) * f y) =
      ∫ y, f y ∂gaussianReal x (radialGaussianVariance t) := by
  symm
  simpa only [radialGaussianKernel, Complex.real_smul] using
    (integral_gaussianReal_eq_integral_smul (f := f) (radialGaussianVariance_ne_zero ht))

theorem radialGaussian_integral_centered {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ →ᵇ ℂ) :
    (∫ y, (radialGaussianKernel t x y : ℂ) * f y) =
      ∫ y, f (x + y) ∂gaussianReal 0 (radialGaussianVariance t) := by
  rw [radialGaussian_integral_measure ht]
  have he : (gaussianReal 0 (radialGaussianVariance t)).map (fun y => x + y) =
      gaussianReal x (radialGaussianVariance t) := by
    simpa only [zero_add] using
      (gaussianReal_map_const_add (μ := 0) (v := radialGaussianVariance t) x)
  rw [← he]
  exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable

theorem radialGaussianVariance_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    radialGaussianVariance t + radialGaussianVariance s = radialGaussianVariance (t + s) := by
  apply NNReal.eq
  simp only [NNReal.coe_add, radialGaussianVariance,
    Real.coe_toNNReal (2 * t) (by positivity), Real.coe_toNNReal (2 * s) (by positivity),
    Real.coe_toNNReal (2 * (t + s)) (by positivity)]
  ring

/-- The actual iterated Gaussian integrals compose, with the literal variance
2t normalization. The existing probability convolution theorem supplies the
Gaussian law; the integral statement has no semigroup premise. -/
theorem radialGaussian_integral_semigroup {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : ℝ) (f : ℝ →ᵇ ℂ) :
    (∫ y, (radialGaussianKernel t x y : ℂ) *
      (∫ z, (radialGaussianKernel s y z : ℂ) * f z)) =
      ∫ z, (radialGaussianKernel (t + s) x z : ℂ) * f z := by
  have hint : Integrable (fun y => f y)
      (gaussianReal x (radialGaussianVariance t) ∗ gaussianReal 0 (radialGaussianVariance s)) := by
    rw [gaussianReal_conv_gaussianReal]
    exact (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (ae_of_all _ (fun y => f.norm_coe_le_norm y))
  rw [radialGaussian_integral_measure ht]
  simp_rw [radialGaussian_integral_centered hs]
  rw [← integral_conv hint, gaussianReal_conv_gaussianReal, add_zero, radialGaussianVariance_add ht hs]
  exact (radialGaussian_integral_measure (add_pos ht hs) x f).symm

end ArithCoh.Jorgenson.Degeneration.Spin
