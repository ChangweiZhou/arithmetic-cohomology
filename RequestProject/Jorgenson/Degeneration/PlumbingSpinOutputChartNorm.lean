module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartCutoff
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

local instance outputChartNormMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance outputChartNormBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

theorem plumbingSpinLaplacianSection_as_chartTest :
    plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts j u A =
      plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j
        ((4 : ℂ) • plumbingSpinChartAdjointTest B τ S P e₁ e₂ he₁ he₂ hcharts j u A) :=
  ((complexFibreGlobalChartTestSection L j).map_smul (4 : ℂ) _).symm

theorem plumbingSpinLaplacianSection_chart_norm_sq :
    ‖complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
      (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts j u A)‖^2 =
      ∫ z in (differentialChart B τ S j).target, (G).weight j z *
        ((H).weight j z * Complex.normSq (complexFibreOriginalLineCoefficient L
          (plumbingSpinChartLaplacianSection B τ S P e₁ e₂ he₁ he₂ hcharts j u A) j z)) := by
  rw [plumbingSpinLaplacianSection_as_chartTest]
  rw [plumbingSpinChartSection_norm_sq]
  apply setIntegral_congr_fun (differentialChart B τ S j).open_target.measurableSet
  intro z hz
  dsimp only

  rw [plumbingSpinChartSection_coefficient]
  rfl
end ArithCoh.Jorgenson.Degeneration.Plumbing
