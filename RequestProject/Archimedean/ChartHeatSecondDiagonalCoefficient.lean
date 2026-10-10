module

public import RequestProject.Archimedean.ChartHeatSecondFrozenEnvelopes
public import RequestProject.Archimedean.HeatKernelSecondFubini

/-! The genuine absolutely convergent metric-jet integral retained by the
second correction. Comparison with the original variable-metric convolution
and its uniform remainder is a separate analytic producer. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondDiagonalConstantNormalized (A H : ℂ → ℝ) (x : ℂ) : ℂ :=
  (((A x * H x) ^ 2 : ℝ) : ℂ) *
    measureHeatConvolution (volume : Measure ℂ) (chartHeatSecondFrozenKernel A H x)
      (measureHeatConvolution (volume : Measure ℂ)
        (chartHeatSecondFrozenResidualJet A H x) (chartHeatSecondFrozenResidualJet A H x)) 1 0 0

def chartHeatSecondDiagonalJetIntegrand (A H : ℂ → ℝ) (x : ℂ)
    (v : (ℝ × ℝ) × (ℂ × ℂ)) : ℂ :=
  (((A x * H x) ^ 2 : ℝ) : ℂ) *
    measureHeatSecondProduct (chartHeatSecondFrozenKernel A H x)
      (chartHeatSecondFrozenResidualJet A H x) 1 0 0 v

theorem chartHeatSecondDiagonalMetricIntegral_integrable
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (x : ℂ) (hx : x ∈ closedBall z₀ R) :
    Integrable (chartHeatSecondDiagonalJetIntegrand A H x)
        (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
          ((volume : Measure ℂ).prod volume)) ∧
      chartHeatSecondDiagonalConstantNormalized A H x =
        ∫ v, chartHeatSecondDiagonalJetIntegrand A H x v
          ∂(((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
            ((volume : Measure ℂ).prod volume)) := by
  obtain ⟨B, hB, C, hC, henv⟩ :=
    exists_chartHeatSecondFrozenEnvelopes hA hH hApos hHpos hKΩ
  obtain ⟨hQ, hJ⟩ := henv x hx 1
  have hi := integrable_measureHeatSecondProduct (volume : Measure ℂ)
    hQ hJ hC zero_lt_one le_rfl (0 : ℂ) 0
  refine ⟨hi.const_mul (((A x * H x) ^ 2 : ℝ) : ℂ), ?_⟩
  unfold chartHeatSecondDiagonalConstantNormalized chartHeatSecondDiagonalJetIntegrand
  rw [measureHeatConvolution_second_eq_product (volume : Measure ℂ)
    hQ hJ hC zero_lt_one le_rfl (0 : ℂ) 0, integral_const_mul]

end ArithCoh.Archimedean
