module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralOperator
public import RequestProject.Jorgenson.Degeneration.SpinLogNeckWeights
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartDifferential
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralWeightGerms
public import RequestProject.Jorgenson.Degeneration.PlumbingCentralNeighborhood
public import RequestProject.Jorgenson.Degeneration.SpinSecondOrderLocality
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartCutoff
public import RequestProject.Jorgenson.Degeneration.SpinLogWeightedCoefficient
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartLaplacian
public import RequestProject.Jorgenson.Degeneration.ChartSecondOrderCutoff
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinFormLaplacian
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartAdjointPairing
public import RequestProject.Jorgenson.Degeneration.SurfaceSmoothAdjointDomain
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartLinePairing
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartDbarPairing
public import RequestProject.Jorgenson.Degeneration.SurfaceSmoothChartCoefficient
public import RequestProject.Jorgenson.Degeneration.ChartCompactSmoothLocalization
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNativeLinePairing
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartNorm
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients

/-! Genuine compactly supported chart sections on the SAME plumbing spin
bundle, with exact native coordinates and original global dbar domain/action.
This supplies actual supported sections for the collar comparison. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

variable (j : S.ι ⊕ Unit)
variable (u : 𝓓(complexFibreLineFrameTarget
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "f" => plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j u
local notation "R" => plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
include B τ S P e₁ e₂ he₁ he₂ hcharts j u

local instance centralLogMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance centralLogBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

omit j u in
theorem plumbingSpinCentral_output_logPullback
    (t : 𝓓(complexFibreLineFrameTarget L (.inr ()),ℂ)) (w : ℂ)
    (hz : Complex.exp w ∈ τ.neck)
    (h₁ : ‖Complex.exp w‖ < (1/4 : ℝ)) (h₂ : ‖neckSwap τ (Complex.exp w)‖ < (1/4 : ℝ)) :
    Spin.logHalfFrame w * complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ()) t A)
      (.inr ()) (Complex.exp w) =
    Spin.weightedSecondOrderCoefficient
      (fun z => (modelDensity τ z.re : ℂ))
      (fun z => (Spin.logFrameMetric (Real.pi/τ.logLength) z.re : ℂ))
      (Spin.logCoefficient t) w := by
  rw [plumbingSpinCentral_output_differential B τ S P e₁ e₂ he₁ he₂ hcharts A t hz h₁ h₂]
  have he := Spin.weightedSecondOrder_log_covariance
    (fun z => (neckModelDensity τ z : ℂ)) (fun z => (Spin.neckFrameMetric τ z : ℂ)) t w
    (fun z => t.contDiff.differentiable (by simp) (Complex.exp z))
    (plumbingSpinCentral_modelNumerator_differentiable B τ S P e₁ e₂ he₁ he₂ hcharts A t hz h₁ h₂)
  have hG : Spin.logAreaCoefficient (fun z => (neckModelDensity τ z : ℂ)) =
      fun z => (modelDensity τ z.re : ℂ) := funext (Spin.logArea_neck τ)
  have hH : Spin.logSpinMetricCoefficient (fun z => (Spin.neckFrameMetric τ z : ℂ)) =
      fun z => (Spin.logFrameMetric (Real.pi/τ.logLength) z.re : ℂ) := funext (Spin.logSpinMetric_neck τ)
  rw [hG,hH] at he
  exact he.symm
end ArithCoh.Jorgenson.Degeneration.Plumbing
