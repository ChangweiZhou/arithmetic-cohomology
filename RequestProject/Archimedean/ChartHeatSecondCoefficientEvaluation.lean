module

public import RequestProject.Archimedean.ChartHeatSecondSpatialCoefficientEvaluation
public import RequestProject.Archimedean.ChartHeatSecondCoefficientTimeMoments

/-! Exact evaluation of the genuine right-associated frozen second coefficient.
The full product is proved absolutely integrable from actual metric envelopes;
its Fubini and translation identities are conclusions of the checked producers. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartHeatSecondDiagonalConstantNormalized_eq_nested_frozen
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R) :
    chartHeatSecondDiagonalConstantNormalized A H x =
      ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ z : ℂ × ℂ,
        chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r z.1 z.2
          ∂((volume : Measure ℂ).prod volume) := by
  obtain ⟨B,hB,C,hC,henv⟩ := exists_chartHeatSecondFrozenEnvelopes hA hH hApos hHpos hKΩ
  obtain ⟨hQ,hJ⟩ := henv x hx 1
  obtain ⟨habs,hfull⟩ := chartHeatSecondDiagonalMetricIntegral_integrable hA hH hApos hHpos hKΩ x hx
  rw [hfull]
  unfold chartHeatSecondDiagonalJetIntegrand
  rw [integral_const_mul,
    integral_measureHeatSecondProduct_eq_nested (volume : Measure ℂ) hQ hJ hC zero_lt_one le_rfl]
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ,
        ((((A x*H x)^2 : ℝ) : ℂ) *
          (chartHeatSecondFrozenKernel A H x (1-s) 0 p *
            (chartHeatSecondFrozenResidualJet A H x (s-r) p q *
              chartHeatSecondFrozenResidualJet A H x r q 0))) := by
      simp only [integral_const_mul]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      have hi := chartHeatSecondFrozenMetricDensity_spatial_integrable
        hA hH hApos hHpos hKΩ hx hs hr
      calc
        _ = ∫ p : ℂ, ∫ q : ℂ,
            chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q := by
          apply integral_congr_ae
          filter_upwards [] with p
          apply integral_congr_ae
          filter_upwards [] with q
          exact chartHeatSecondFrozenProduct_density A H x (hApos x (hKΩ hx)).ne'
            (hHpos x (hKΩ hx)).ne' (sub_pos.mpr hs.2).ne' (sub_pos.mpr hr.2).ne' hr.1.ne' p q
        _ = _ := (integral_prod _ hi).symm

/-- The positive second correction has this exact constant. Combining it
with the negative first correction is a separate final heat comparison. -/
theorem chartHeatSecondDiagonalConstantNormalized_eq_metric_jets
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R) :
    chartHeatSecondDiagonalConstantNormalized A H x =
      -(chartHeatMetricJetGradientSquare A x : ℂ) /
        ((24*Real.pi*(A x)^3*H x : ℝ) : ℂ) -
      chartHeatLogMetricDerivative H x * chartHeatMetricJetDbar A x /
        ((3*Real.pi*(A x)^2*H x : ℝ) : ℂ) := by
  let c : ℂ := ((1/(Real.pi*H x*(A x)^2) : ℝ) : ℂ)
  let g : ℂ := -(chartHeatMetricJetGradientSquare A x : ℂ)/(2*(A x : ℂ))
  let d : ℂ := -chartHeatLogMetricDerivative H x*(2*chartHeatMetricJetDbar A x)
  have hi : chartHeatSecondDiagonalConstantNormalized A H x =
      c*(∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s,
        ((2*(1-s)-1+6*(s-r)*r : ℝ) : ℂ)*g+((1-s : ℝ) : ℂ)*d) := by
    rw [chartHeatSecondDiagonalConstantNormalized_eq_nested_frozen hA hH hApos hHpos hKΩ hx]
    calc
      _ = ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s,
          c*(((2*(1-s)-1+6*(s-r)*r : ℝ) : ℂ)*g+((1-s : ℝ) : ℂ)*d) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r hr
        dsimp only
        rw [integral_chartHeatSecondFrozenMetricDensity_spatial hA hH hApos hHpos hKΩ hx hs hr]
        dsimp [c,g,d]
        push_cast
        ring
      _ = _ := by simp only [integral_const_mul]
  rw [hi, integral_chartHeatSecondTime_metric_factors]
  dsimp [c,g,d]
  push_cast
  have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hApos x (hKΩ hx)).ne'
  have hhC : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hHpos x (hKΩ hx)).ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [haC,hhC,hpiC]
  <;> ring

end ArithCoh.Archimedean
