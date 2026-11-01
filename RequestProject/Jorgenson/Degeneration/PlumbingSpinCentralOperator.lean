module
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

local instance centralOperatorMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance centralOperatorBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

omit j u in
theorem plumbingSpinCentral_output_differential
    (t : 𝓓(complexFibreLineFrameTarget L (.inr ()),ℂ))
    {z : ℂ} (hz : z ∈ τ.neck)
    (h₁ : ‖z‖ < (1/4 : ℝ)) (h₂ : ‖neckSwap τ z‖ < (1/4 : ℝ)) :
    complexFibreOriginalLineCoefficient L
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ()) t A)
      (.inr ()) z =
      Spin.weightedSecondOrderCoefficient (fun w => (neckModelDensity τ w : ℂ))
        (fun w => (Spin.neckFrameMetric τ w : ℂ)) t z := by
  rw [plumbingSpinChartLaplacianSection_differential]
  obtain ⟨hG,hH⟩ := plumbingSpinCentralWeight_germs B τ S P e₁ e₂ he₁ he₂ hcharts A hz h₁ h₂
  apply Spin.weightedSecondOrder_germ
  · filter_upwards [hG] with w hw
    exact congrArg Complex.ofReal hw
  · filter_upwards [hH] with w hw
    exact congrArg Complex.ofReal hw
  · exact Filter.EventuallyEq.rfl
include A in
omit j u in
theorem plumbingSpinCentral_modelNumerator_differentiable
    (t : 𝓓(complexFibreLineFrameTarget L (.inr ()),ℂ))
    {z : ℂ} (hz : z ∈ τ.neck)
    (h₁ : ‖z‖ < (1/4 : ℝ)) (h₂ : ‖neckSwap τ z‖ < (1/4 : ℝ)) :
    DifferentiableAt ℝ (fun w => (Spin.neckFrameMetric τ w : ℂ) * localDbar t w) z := by
  obtain ⟨_,hH⟩ := plumbingSpinCentralWeight_germs B τ S P e₁ e₂ he₁ he₂ hcharts A hz h₁ h₂
  have he : (chartLineMetricMulTest ((H).weight (.inr ())) ((H).smooth (.inr ()))
      (chartDbar _ t) : ℂ → ℂ) =ᶠ[𝓝 z]
        (fun w => (Spin.neckFrameMetric τ w : ℂ) * localDbar t w) := by
    filter_upwards [hH] with w hw
    change (((H).weight (.inr ()) w : ℂ) * localDbar t w) = _
    rw [hw]
  exact he.differentiableAt_iff.mp
    ((chartLineMetricMulTest ((H).weight (.inr ())) ((H).smooth (.inr ()))
      (chartDbar _ t)).contDiff.differentiable (by simp) z)
end ArithCoh.Jorgenson.Degeneration.Plumbing

