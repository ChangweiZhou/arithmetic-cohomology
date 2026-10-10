module

public import RequestProject.Archimedean.ChartHeatWirtingerTrace
public import RequestProject.Archimedean.ChartHeatLogarithmicDiagonalCoefficient
public import RequestProject.Archimedean.ChartHeatRetainedUnitDiagonalAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The literal logarithmic connection has curvature one quarter of the
real Laplacian of the logarithm of the fibre metric. -/

@[expose] public noncomputable section

open Filter
open scoped Topology ContDiff
open scoped Distributions
open TopologicalSpace Set Metric

namespace ArithCoh.Archimedean

theorem chartHeatLogMetricDerivative_eq_realWirtinger_log
    {H : ℂ → ℝ} {x : ℂ} (hH : DifferentiableAt ℝ H x) (hHx : H x ≠ 0) :
    chartHeatLogMetricDerivative H x =
      chartHeatRealWirtinger (fun y => Real.log (H y)) x := by
  have hc : HasFDerivAt (fun w => (H w : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ H x)) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp x hH.hasFDerivAt
  unfold chartHeatLogMetricDerivative chartHeatRealWirtinger
  rw [hc.fderiv, fderiv.log hH hHx]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem chartHeatLogMetricJetDbar_eq_log_trace
    {H : ℂ → ℝ} {x : ℂ} (hH : ContDiffAt ℝ 2 H x) (hHx : 0 < H x) :
    chartHeatLogMetricJetDbar H x =
      (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) / 4 := by
  have heq : chartHeatLogMetricDerivative H =ᶠ[𝓝 x]
      chartHeatRealWirtinger (fun y => Real.log (H y)) := by
    filter_upwards [hH.eventually (by norm_num),
      hH.continuousAt.eventually_ne hHx.ne'] with y hy hny
    exact chartHeatLogMetricDerivative_eq_realWirtinger_log
      (hy.differentiableAt (by norm_num)) hny
  have hd : fderiv ℝ (chartHeatLogMetricDerivative H) x =
      fderiv ℝ (chartHeatRealWirtinger (fun y => Real.log (H y))) x := heq.fderiv_eq
  unfold chartHeatLogMetricJetDbar
  rw [hd]
  exact chartHeatRealWirtinger_dbar_eq_trace (hH.log hHx.ne')

theorem chartHeatDiagonalCorrectionConstant_eq_logarithmic_traces
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R) :
    chartHeatDiagonalCorrectionConstant A H x =
      -(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
        ((24 * Real.pi * A x * H x : ℝ) : ℂ) -
      (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
        ((8 * Real.pi * A x * H x : ℝ) : ℂ) := by
  have hHx : ContDiffAt ℝ 2 H x :=
    (contDiffAt_infty.mp (hH.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx)))) 2
  rw [chartHeatDiagonalCorrectionConstant_eq_logarithmic_metric_jets
    hA hH hApos hHpos hKΩ hx,
    chartHeatLogMetricJetDbar_eq_log_trace hHx (hHpos x (hKΩ hx))]
  push_cast
  ring

theorem exists_chartHeatRetainedUnitDiagonalCurvatureAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R, isOpen_ball⟩ : Opens ℂ), ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ C ≥ 0, ∀ x ∈ closedBall z₀ r, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ‖chartHeatRetainedUnitDiagonal A H ψ (ε^2) x -
          (((Real.pi*(ε^2)*H x : ℝ) : ℂ)⁻¹ -
            (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
              ((24*Real.pi*A x*H x : ℝ) : ℂ) -
            (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
              ((8*Real.pi*A x*H x : ℝ) : ℂ))‖ ≤ C*ε := by
  obtain ⟨ψ,hψ,hψone,C,hC,hbound⟩ :=
    exists_chartHeatRetainedUnitDiagonalAsymptotic hA hH hApos hHpos hKΩ hgap
  refine ⟨ψ,hψ,hψone,C,hC,?_⟩
  intro x hx ε hε hε1
  have hxR : x ∈ closedBall z₀ R :=
    show dist x z₀ ≤ R from le_trans (show dist x z₀ ≤ r from hx) hgap.le
  have hb := hbound x hx ε hε hε1
  rw [chartHeatDiagonalCorrectionConstant_eq_logarithmic_traces
    hA hH hApos hHpos hKΩ hxR] at hb
  simpa only [sub_eq_add_neg, neg_div, add_assoc] using hb

end ArithCoh.Archimedean
