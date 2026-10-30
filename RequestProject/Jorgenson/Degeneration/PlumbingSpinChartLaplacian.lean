module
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

local instance chartLaplacianMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance chartLaplacianBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

theorem plumbingSpinChartSection_mem_formLaplacianDomain :
    complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H f ∈
    (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain := by
  rw [plumbingSpinFormLaplacian_domain_iff]
  refine ⟨plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f, ?_⟩
  rw [plumbingSpinDbar_onSmooth]
  exact plumbingSpinChart_dbar_mem_adjointDomain B τ S P e₁ e₂ he₁ he₂ hcharts j u A

theorem plumbingSpinChartSection_formLaplacian_action :
    plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H f,
        plumbingSpinChartSection_mem_formLaplacianDomain B τ S P e₁ e₂ he₁ he₂ hcharts j u A⟩ =
      (4 : ℂ) • complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
        (plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j
          (plumbingSpinChartAdjointTest B τ S P e₁ e₂ he₁ he₂ hcharts j u A)) := by
  let x := complexFibreLineL2Embedding L
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H f
  have hx := plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f
  have hd : plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨x,hx⟩ ∈
      (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).adjoint.domain := by
    rw [plumbingSpinDbar_onSmooth]
    exact plumbingSpinChart_dbar_mem_adjointDomain B τ S P e₁ e₂ he₁ he₂ hcharts j u A
  obtain ⟨hΔ,he⟩ := plumbingSpinComposite_mem_laplacianDomain B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨x,hx⟩ hd
  change (4 : ℂ) • plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨x,_⟩ = _
  rw [he]
  congr 1
  simpa only [x, plumbingSpinDbar_onSmooth] using
    plumbingSpinChart_adjoint_action B τ S P e₁ e₂ he₁ he₂ hcharts j u A

end ArithCoh.Jorgenson.Degeneration.Plumbing

