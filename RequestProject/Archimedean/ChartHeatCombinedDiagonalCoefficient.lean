module

public import RequestProject.Archimedean.ChartHeatSecondCoefficientEvaluation

/-! The exact combination of the two genuine local correction constants.
The signs follow Q₀ - Q₀*R + Q₀*(R*R). This algebraic coefficient identity
does not identify that local expression with a global heat kernel. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatDiagonalCorrectionConstant (A H : ℂ → ℝ) (x : ℂ) : ℂ :=
  -chartHeatFirstDiagonalConstantNormalized A H x +
    chartHeatSecondDiagonalConstantNormalized A H x

theorem chartHeatDiagonalCorrectionConstant_eq_metric_jets
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R) :
    chartHeatDiagonalCorrectionConstant A H x =
      -(chartHeatMetricJetLaplacian A x : ℂ) /
        ((24 * Real.pi * (A x)^2 * H x : ℝ) : ℂ) +
      (chartHeatMetricJetGradientSquare A x : ℂ) /
        ((24 * Real.pi * (A x)^3 * H x : ℝ) : ℂ) -
      chartHeatLogMetricJetDbar H x / ((2 * Real.pi * A x * H x : ℝ) : ℂ) := by
  unfold chartHeatDiagonalCorrectionConstant
  rw [chartHeatFirstDiagonalConstantNormalized_eq_metric_jets
      (hApos x (hKΩ hx)) (hHpos x (hKΩ hx)),
    chartHeatSecondDiagonalConstantNormalized_eq_metric_jets hA hH hApos hHpos hKΩ hx]
  push_cast
  have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hApos x (hKΩ hx)).ne'
  have hhC : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hHpos x (hKΩ hx)).ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [haC, hhC, hpiC]
  <;> ring

theorem chartHeatDiagonalCorrectionConstant_eq_metric_trace_quotient
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R) :
    chartHeatDiagonalCorrectionConstant A H x =
      -((chartHeatMetricJetLaplacian A x / A x -
          chartHeatMetricJetGradientSquare A x / (A x)^2 : ℝ) : ℂ) /
        ((24 * Real.pi * A x * H x : ℝ) : ℂ) -
      chartHeatLogMetricJetDbar H x / ((2 * Real.pi * A x * H x : ℝ) : ℂ) := by
  rw [chartHeatDiagonalCorrectionConstant_eq_metric_jets hA hH hApos hHpos hKΩ hx]
  push_cast
  have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hApos x (hKΩ hx)).ne'
  have hhC : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hHpos x (hKΩ hx)).ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [haC, hhC, hpiC]
  <;> ring

end ArithCoh.Archimedean
