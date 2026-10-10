module

public import RequestProject.Archimedean.ChartHeatNormalizedAmplitudeBounds
public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability

/-! Actual frozen metric jets for the retained right-associated second
correction. These kernels use the original metric values and first derivatives. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

def chartHeatSecondFrozenKernel (A H : ℂ → ℝ) (x : ℂ)
    (t : ℝ) (p q : ℂ) : ℂ :=
  (((Real.pi * t * H x)⁻¹ : ℝ) : ℂ) *
    (Real.exp (-(A x / t) * ‖p - q‖ ^ 2) : ℂ)

def chartHeatSecondFrozenResidualJet (A H : ℂ → ℝ) (x : ℂ)
    (t : ℝ) (p q : ℂ) : ℂ :=
  (((Real.pi * t * H x * A x)⁻¹ : ℝ) : ℂ) *
    ((fderiv ℝ A x (p - q) : ℂ) *
        ((-1 / t + A x * ‖p - q‖ ^ 2 / t ^ 2 : ℝ) : ℂ) +
      ((A x / t : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * (p - q)) *
    (Real.exp (-(A x / t) * ‖p - q‖ ^ 2) : ℂ)

/-- The leading residual has its actual parabolic degree minus three. The
spatial polynomial is exactly the previously computed linear amplitude jet. -/
theorem chartHeatSecondFrozenResidualJet_rescale {A H : ℂ → ℝ} {x : ℂ}
    {ε : ℝ} (hε : ε ≠ 0) (hA : A x ≠ 0) (hH : H x ≠ 0) (p q : ℂ) :
    chartHeatSecondFrozenResidualJet A H x (ε ^ 2) p q =
      (((Real.pi * H x * A x * ε ^ 3)⁻¹ : ℝ) : ℂ) *
        chartHeatNormalizedAmplitudeLinearJet A H x 0 (ε⁻¹ • (p - q)) *
        (Real.exp (-A x * ‖ε⁻¹ • (p - q)‖ ^ 2) : ℂ) := by
  let r := ε⁻¹ • (p - q)
  have hd : p - q = ε • r := by
    dsimp only [r]
    rw [smul_smul, mul_inv_cancel₀ hε, one_smul]
  have hn : ‖p - q‖ ^ 2 = ε ^ 2 * ‖r‖ ^ 2 := by
    rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hDA : fderiv ℝ A x (p - q) = ε * fderiv ℝ A x r := by
    rw [hd]
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul ε r
  have he : -(A x / ε ^ 2) * ‖p - q‖ ^ 2 = -A x * ‖r‖ ^ 2 := by
    rw [hn]
    field_simp [hε]
  unfold chartHeatSecondFrozenResidualJet
  rw [he, hDA, hn]
  change _ = (((Real.pi * H x * A x * ε ^ 3)⁻¹ : ℝ) : ℂ) *
      chartHeatNormalizedAmplitudeLinearJet A H x 0 r * (Real.exp (-A x * ‖r‖ ^ 2) : ℂ)
  rw [hd, Complex.real_smul]
  simp only [chartHeatNormalizedAmplitudeLinearJet, sub_zero, mul_one]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr hε, Complex.ofReal_ne_zero.mpr hA,
    Complex.ofReal_ne_zero.mpr hH]
  <;> ring

end ArithCoh.Archimedean
