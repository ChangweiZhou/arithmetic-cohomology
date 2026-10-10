module

public import RequestProject.Archimedean.ChartHeatFirstCorrectionRemainder
public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Integration of the constructed first-correction error under a measurable
bounded chart cutoff. The cutoff's support condition is geometric; the Gaussian
remainder and its integrability are conclusions from the actual metrics. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- The local cutoff may be supplied by the finite-chart construction. No
remainder estimate or expansion hypothesis is supplied: those come from the
actual smooth positive A,H. Measurability is stated explicitly to ensure the
Bochner integral is genuine. -/
theorem exists_chartHeatFirstCorrectionIntegralError_bound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ γ : ℝ × ℂ → ℂ,
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1) →
      (∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, γ (v, r) ≠ 0 →
        x + (ε * Real.sqrt (v * (1 - v))) • r ∈ closedBall z₀ R) →
      AEStronglyMeasurable
        (fun q : ℝ × ℂ => γ q * chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) →
      Integrable
        (fun q : ℝ × ℂ => γ q * chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
      ‖∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ,
        γ (v, r) * chartHeatFirstCorrectionNormalizedError A H x ε v r‖ ≤ C * ε := by
  obtain ⟨α, hα, C₀, hC₀, herror⟩ :=
    exists_chartHeatFirstCorrectionNormalizedError_bound hA hH hApos hHpos hKΩ
  let G := chartHeatGaussianPolynomialConstant α 10 * (2 * Real.pi / α)
  have hG : 0 ≤ G := by dsimp [G, chartHeatGaussianPolynomialConstant]; positivity
  refine ⟨C₀ * G, mul_nonneg hC₀ hG, ?_⟩
  intro x hx ε hε γ hγ hsupport hmeas
  let P : ℂ → ℝ := fun r => (1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ × ℂ → ℂ := fun q => γ q * chartHeatFirstCorrectionNormalizedError A H x ε q.1 q.2
  have hP : Integrable P := integrable_chartHeatGaussian_one_add_norm_pow hα 10
  have hmajor : Integrable (fun q : ℝ × ℂ => (C₀ * ε) * P q.2) (μ.prod volume) :=
    (hP.const_mul (C₀ * ε)).comp_snd μ
  have hpoint : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖F (v, r)‖ ≤ C₀ * ε * P r := by
    intro v hv r
    by_cases hz : γ (v, r) = 0
    · simp only [F, hz, zero_mul, norm_zero]
      dsimp [P]
      positivity
    · have he : ‖chartHeatFirstCorrectionNormalizedError A H x ε v r‖ ≤
          C₀ * ε * P r := by
        simpa only [P, mul_assoc] using herror x hx ε hε v hv r (hsupport v hv r hz)
      calc
        _ = ‖γ (v, r)‖ * ‖chartHeatFirstCorrectionNormalizedError A H x ε v r‖ := norm_mul _ _
        _ ≤ 1 * (C₀ * ε * P r) := mul_le_mul (hγ v hv r) he (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
  have hvAE : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hdom : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, ‖F q‖ ≤ (C₀ * ε) * P q.2 := by
    filter_upwards [hvAE] with q hq
    exact hpoint q.1 hq q.2
  have hF : Integrable F (μ.prod volume) := hmajor.mono' hmeas hdom
  refine ⟨hF, ?_⟩
  have hi : (∫ q : ℝ × ℂ, (C₀ * ε) * P q.2 ∂μ.prod volume) =
      (C₀ * ε) * (∫ r : ℂ, P r) := by
    rw [integral_prod_mul (fun _ : ℝ => C₀ * ε) P]
    simp [μ, measureReal_def, Real.volume_Ioo]
  calc
    _ = ‖∫ q : ℝ × ℂ, F q ∂μ.prod volume‖ := by
      rw [integral_prod F hF]
    _ ≤ ∫ q : ℝ × ℂ, ‖F q‖ ∂μ.prod volume := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × ℂ, (C₀ * ε) * P q.2 ∂μ.prod volume :=
      integral_mono_ae hF.norm hmajor hdom
    _ = (C₀ * ε) * (∫ r : ℂ, P r) := hi
    _ ≤ (C₀ * ε) * G := mul_le_mul_of_nonneg_left
      (integral_chartHeatGaussian_one_add_norm_pow_le hα 10) (mul_nonneg hC₀ hε.le)
    _ = _ := by ring

end ArithCoh.Archimedean
