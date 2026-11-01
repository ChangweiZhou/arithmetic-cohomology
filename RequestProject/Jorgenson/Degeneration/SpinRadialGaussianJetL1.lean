module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianDomain
public import RequestProject.Jorgenson.Degeneration.SpinRadialProfileSchur

/-! # Integrable literal Gaussian jets and their actual L² kernel operators -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialPolynomialGaussian_integrable (b x : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fun r : ℝ => (r - x) ^ n * Real.exp (-b * (r - x) ^ 2)) := by
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
      (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)).comp_sub_right x

theorem radialGaussianKernel_deriv_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (deriv (radialGaussianKernel t x)) := by
  have hh := (radialPolynomialGaussian_integrable (1 / (4 * t)) x (by positivity) 1).const_mul
    (-(Real.sqrt (4 * Real.pi * t))⁻¹ / (2 * t))
  convert hh using 1
  funext r
  rw [(radialGaussianKernel_spatial_hasDerivAt ht x r).deriv, radialGaussianKernel_formula ht]
  simp only [pow_one]
  have he : -(r - x) ^ 2 / (4 * t) = -(1 / (4 * t)) * (r - x) ^ 2 := by ring
  rw [he]
  ring

theorem radialGaussianKernel_second_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (deriv (deriv (radialGaussianKernel t x))) := by
  let c := (Real.sqrt (4 * Real.pi * t))⁻¹
  have hh := ((radialPolynomialGaussian_integrable (1 / (4 * t)) x (by positivity) 2).const_mul
    (c / (4 * t ^ 2))).sub
    ((radialPolynomialGaussian_integrable (1 / (4 * t)) x (by positivity) 0).const_mul (c / (2 * t)))
  convert hh using 1
  funext r
  rw [(radialGaussianKernel_second_hasDerivAt ht x r).deriv, radialGaussianKernel_formula ht]
  simp only [pow_zero, one_mul]
  have he : -(r - x) ^ 2 / (4 * t) = -(1 / (4 * t)) * (r - x) ^ 2 := by ring
  rw [he]
  dsimp [c]
  ring

theorem radialComplexGaussian_second_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (deriv (deriv (radialComplexGaussian t x))) := by
  rw [funext (radialComplexGaussian_second ht x)]
  exact (radialGaussianKernel_second_integrable ht x).ofReal

theorem radialComplexGaussian_second_continuous (t x : ℝ) :
    Continuous (deriv (deriv (radialComplexGaussian t x))) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
    (radialComplexGaussian_contDiff t x)).2).2.continuous

def radialGaussianSecondOperator (t : ℝ) (ht : 0 < t) : RadialL2 →L[ℂ] RadialL2 :=
  radialProfileOperator (deriv (deriv (radialComplexGaussian t 0)))
    (radialComplexGaussian_second_continuous t 0) (radialComplexGaussian_second_integrable ht 0)

theorem radialGaussianSecondOperator_ae (t : ℝ) (ht : 0 < t) (u : RadialL2) :
    (radialGaussianSecondOperator t ht u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, deriv (deriv (radialComplexGaussian t 0)) (x - y) * u y :=
  radialProfileOperator_ae _ _ _ u

end ArithCoh.Jorgenson.Degeneration.Spin
