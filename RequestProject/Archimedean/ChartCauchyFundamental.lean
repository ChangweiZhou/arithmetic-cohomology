module

public import RequestProject.Archimedean.ChartCauchyWirtinger
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
public import RequestProject.Archimedean.ChartCauchySquareBoundary

/-!
# The Cauchy fundamental-solution calculation

Analytic ingredients for the distributional identity of the literal singular
kernel, for ordinary area measure and the fixed Wirtinger factor `1/2`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology ContDiff Interval

namespace ArithCoh.Archimedean

/-- The derivative coefficient of a continuously differentiable function is continuous. -/
theorem localDbar_continuous {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (localDbar φ) :=
  dbarCoefficient.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- Applying the derivative coefficient does not enlarge compact support. -/
theorem localDbar_hasCompactSupport {φ : ℂ → ℂ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (localDbar φ) :=
  (hφ.fderiv ℝ).comp_left (map_zero dbarCoefficient)

/-- The singular integrand in the fundamental-solution identity is genuinely integrable. -/
theorem complexInv_mul_localDbar_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun z : ℂ => z⁻¹ * localDbar φ z) volume := by
  exact complexInv_locallyIntegrable.integrable_smul_right_of_hasCompactSupport
    (localDbar_continuous hφ) (localDbar_hasCompactSupport hc)

/-- The actual quotient rule away from the pole. -/
theorem localDbar_div_id {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : z ≠ 0) :
    localDbar (fun w => φ w / w) z = z⁻¹ * localDbar φ z := by
  simpa only [div_eq_mul_inv, mul_comm] using
    localDbar_mul_of_hasDerivAt hφ (hasDerivAt_inv hz)

/-- The real Green integrand is exactly `2i` times the Wirtinger coefficient. -/
theorem green_integrand_eq_localDbar (φ : ℂ → ℂ) (z : ℂ) :
    I * fderiv ℝ φ z 1 - fderiv ℝ φ z I = (2 * I) * localDbar φ z := by
  simp only [localDbar, dbarCoefficient_apply]
  have hI : I * I = -(1 : ℂ) := I_mul_I
  calc
    _ = I * fderiv ℝ φ z 1 + (I * I) * fderiv ℝ φ z I := by rw [hI]; ring
    _ = _ := by ring

/-- Green's theorem for the quotient on any closed rectangle avoiding its pole. -/
theorem integral_boundary_rect_div_id {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (a b : ℂ)
    (hzero : ∀ z ∈ ([[a.re, b.re]] ×ℂ [[a.im, b.im]]), z ≠ 0) :
    (∫ x : ℝ in a.re..b.re, φ (x + a.im * I) / (x + a.im * I)) -
        (∫ x : ℝ in a.re..b.re, φ (x + b.im * I) / (x + b.im * I)) +
        I * (∫ y : ℝ in a.im..b.im, φ (b.re + y * I) / (b.re + y * I)) -
        I * (∫ y : ℝ in a.im..b.im, φ (a.re + y * I) / (a.re + y * I)) =
      ∫ x : ℝ in a.re..b.re, ∫ y : ℝ in a.im..b.im,
        (2 * I) * ((x + y * I)⁻¹ * localDbar φ (x + y * I)) := by
  have hd : DifferentiableOn ℝ (fun z => φ z / z)
      ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) := by
    intro z hz
    have hinv : DifferentiableAt ℝ (fun w : ℂ => w⁻¹) z :=
      (hasDerivAt_inv (hzero z hz)).complexToReal_fderiv.differentiableAt
    simpa only [div_eq_mul_inv] using
      ((hφ.differentiable one_ne_zero z).mul hinv).differentiableWithinAt
  have hi : IntegrableOn (fun z => I * fderiv ℝ (fun w => φ w / w) z 1 -
      fderiv ℝ (fun w => φ w / w) z I)
      ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) := by
    have hc : ContinuousOn (fun z => (2 * I) * (z⁻¹ * localDbar φ z))
        ([[a.re, b.re]] ×ℂ [[a.im, b.im]]) :=
      continuousOn_const.mul ((continuousOn_id.inv₀ hzero).mul
        (localDbar_continuous hφ).continuousOn)
    apply (hc.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc)).congr_fun
      (s := [[a.re, b.re]] ×ℂ [[a.im, b.im]]) ?_
      (isCompact_uIcc.reProdIm isCompact_uIcc).measurableSet
    intro z hz
    dsimp only
    rw [green_integrand_eq_localDbar, localDbar_div_id
      (hφ.differentiable one_ne_zero z) (hzero z hz)]
  have hg := Complex.integral_boundary_rect_of_differentiableOn_real
    (fun z => φ z / z) a b hd hi
  simp only [smul_eq_mul] at hg
  rw [hg]
  apply intervalIntegral.integral_congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  have hz : (x : ℂ) + y * I ∈ [[a.re, b.re]] ×ℂ [[a.im, b.im]] := by
    simpa [mem_reProdIm] using And.intro hx hy
  dsimp only
  rw [green_integrand_eq_localDbar, localDbar_div_id
    (hφ.differentiable one_ne_zero _) (hzero _ hz)]

end ArithCoh.Archimedean
