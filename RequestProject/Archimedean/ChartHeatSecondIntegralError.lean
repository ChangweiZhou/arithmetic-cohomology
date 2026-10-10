module

public import RequestProject.Archimedean.ChartHeatSecondCutoffMeasurability

/-! Uniform O(epsilon) after integrating the actual second-correction
metric remainder on the full time/space product. Absolute integrability is
a conclusion from smooth metrics, not a supplied comparison hypothesis. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatSecondIntegralErrorBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ,
      AEStronglyMeasurable γ chartHeatSecondUnitProductMeasure →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        ‖γ ((s,r),(p,q))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 0 →
          x + ε • p ∈ closedBall z₀ R ∧ x + ε • q ∈ closedBall z₀ R) →
      Integrable (chartHeatSecondCutoffError A H x ε γ) chartHeatSecondUnitProductMeasure ∧
        ‖∫ z, chartHeatSecondCutoffError A H x ε γ z ∂chartHeatSecondUnitProductMeasure‖ ≤ C * ε := by
  obtain ⟨c, hc, N, hN, hbound⟩ := exists_chartHeatSecondDensityRemainderBound
    hA hH hApos hHpos hKΩ
  let M := ∫ z, chartHeatSecondGaussianMajorant c z ∂chartHeatSecondUnitProductMeasure
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨N * M, mul_nonneg hN hM, ?_⟩
  intro x hx ε hε γ hγ hγbound hsupport
  have hm := aestronglyMeasurable_chartHeatSecondCutoffError hA.continuousOn hH hHpos
    (hKΩ hx) ε hγ (fun s hs r hr p q hg =>
      ⟨hKΩ (hsupport s hs r hr p q hg).1, hKΩ (hsupport s hs r hr p q hg).2⟩)
  have hi := (integrable_chartHeatSecondGaussianMajorant hc).const_mul (N * ε)
  have hb : ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      ‖chartHeatSecondCutoffError A H x ε γ z‖ ≤
        (N * ε) * chartHeatSecondGaussianMajorant c z := by
    filter_upwards [chartHeatSecondUnitProductMeasure_ae_times] with z hz
    rcases z with ⟨⟨s,r⟩,⟨p,q⟩⟩
    by_cases hrs : r < s
    · simp only [chartHeatSecondCutoffError, if_pos hrs]
      by_cases hg : γ ((s,r),(p,q)) = 0
      · simp only [hg, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
      · have hr : r ∈ Ioo (0 : ℝ) s := ⟨hz.2.1,hrs⟩
        obtain ⟨hp, hq⟩ := hsupport s hz.1 r hr p q hg
        rw [norm_mul]
        calc
          _ ≤ 1 * ‖chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q -
              chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q‖ :=
            mul_le_mul_of_nonneg_right (hγbound s hz.1 r hr p q) (norm_nonneg _)
          _ ≤ _ := by
            rw [one_mul]
            exact hbound x hx ε hε s hz.1 r hr p q hp hq
    · simp only [chartHeatSecondCutoffError, if_neg hrs, norm_zero]
      exact mul_nonneg (mul_nonneg hN hε.le) (norm_nonneg _)
  have herr : Integrable (chartHeatSecondCutoffError A H x ε γ) chartHeatSecondUnitProductMeasure :=
    hi.mono' hm hb
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ∫ z, ‖chartHeatSecondCutoffError A H x ε γ z‖ ∂chartHeatSecondUnitProductMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (N * ε) * chartHeatSecondGaussianMajorant c z ∂chartHeatSecondUnitProductMeasure :=
      integral_mono_ae herr.norm hi hb
    _ = (N * ε) * M := integral_const_mul _ _
    _ = _ := by ring

end ArithCoh.Archimedean
