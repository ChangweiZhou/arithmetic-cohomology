module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinLaplacianHilbertNorm
public import RequestProject.Jorgenson.Degeneration.SpinOriginalRadialNorm
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinLaplacianOutputNorm
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinOutputChartNorm
public import RequestProject.Jorgenson.Degeneration.SpinSeparatedAnnulusMass
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinWholeNeckLaplacian
public import RequestProject.Jorgenson.Degeneration.SpinNeckMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckLaplacian
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinLaplacianSupport
public import RequestProject.Jorgenson.Degeneration.SpinCentralRadialOutputSupport
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralLogOperator
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckModes
public import RequestProject.Jorgenson.Degeneration.SpinCollarRadialCore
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
open Set Topology TopologicalSpace MeasureTheory MeasureTheory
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

local instance operatorNormMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance operatorNormBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

omit j u in
theorem plumbingSpinCentralMode_originalOperator_norm (n : ℤ)
    (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
        (plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)),
        plumbingSpinChartSection_mem_formLaplacianDomain B τ S P e₁ e₂ he₁ he₂ hcharts
          (.inr ()) (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A⟩‖^2 =
      2*Real.pi * ‖Spin.closedRadialLaplacian (2*Real.pi*(Real.pi/τ.logLength))
        (Cylinder.frequency n (1/2)) (Spin.plumbingModeLength_ne_zero τ)
        ⟨Spin.testL2 (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)),
          Spin.plumbingRadialTest_mem_originalLaplacian τ n (Spin.centralProfile τ v)⟩‖^2 := by
  unfold plumbingSpinNeckModeSection
  rw [plumbingSpinChartLaplacianSection_action]
  rw [plumbingSpinCentralMode_output_hilbert_norm]
  rw [Spin.closedRadialLaplacian_onTest, Spin.originalRadialTest_norm_sq]
end ArithCoh.Jorgenson.Degeneration.Plumbing
