module

public import RequestProject.Archimedean.ChartHeatCombinedDiagonalCoefficient
public import RequestProject.Archimedean.ChartHeatLogarithmicMetricJets

/-! The local correction constant in logarithmic metric form. The Hessian
of log A is the actual second derivative of the positive coefficient.
This does not assert identification with a global heat kernel. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartHeatDiagonalCorrectionConstant_eq_logarithmic_metric_jets
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R) :
    chartHeatDiagonalCorrectionConstant A H x =
      -(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
        ((24 * Real.pi * A x * H x : ℝ) : ℂ) -
      chartHeatLogMetricJetDbar H x / ((2 * Real.pi * A x * H x : ℝ) : ℂ) := by
  have hAx : ContDiffAt ℝ 2 A x :=
    (contDiffAt_infty.mp (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx)))) 2
  have htrace : chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x =
      chartHeatMetricJetLaplacian A x / A x -
        chartHeatMetricJetGradientSquare A x / (A x)^2 := by
    simpa only [chartHeatMetricJetLaplacian, chartHeatMetricJetGradientSquare] using
      chartHeat_logMetricJet_trace hAx (hApos x (hKΩ hx))
  rw [htrace]
  exact chartHeatDiagonalCorrectionConstant_eq_metric_trace_quotient hA hH hApos hHpos hKΩ hx

end ArithCoh.Archimedean
