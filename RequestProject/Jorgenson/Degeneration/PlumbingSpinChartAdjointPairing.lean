module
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

local instance chartAdjointPairMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance chartAdjointPairBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

def plumbingSpinChartAdjointTest : 𝓓(complexFibreLineFrameTarget L j,ℂ) :=
  chartWeightedDbarAdjointTest ((G).weight j) ((H).weight j)
    ((G).smooth j) ((H).smooth j) ((G).positive j) ((H).positive j)
    (chartDbar _ u)

theorem plumbingSpinChart_smooth_adjoint_pairing :
    ⟪complexFibreLineL2SmoothDbar L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) H G f,
      complexFibreLineL2SmoothDbar L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) H G g⟫_ℂ =
    ⟪complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
        (plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j
          (plumbingSpinChartAdjointTest B τ S P e₁ e₂ he₁ he₂ hcharts j u A)),
      complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H g⟫_ℂ := by
  rw [plumbingSpinChartDbarPairing_integral B τ S P e₁ e₂ he₁ he₂ hcharts j u A g,
    plumbingSpinChartLinePairing_integral B τ S P e₁ e₂ he₁ he₂ hcharts j
      (plumbingSpinChartAdjointTest B τ S P e₁ e₂ he₁ he₂ hcharts j u A) A g]
  have he := chartSmooth_adjoint_setPairing (complexFibreLineFrameTarget L j) u
    (complexFibreOriginalLineCoefficient L g j)
    (originalLineCoefficient_contDiffOn L g j)
    ((G).weight j) ((H).weight j) ((G).smooth j) ((H).smooth j)
    ((G).positive j) ((H).positive j)
  calc
    _ = ∫ z in (φ j).target, ((H).weight j z : ℂ) * star (chartDbar _ u z) *
        localDbar (complexFibreOriginalLineCoefficient L g j) z := by
      apply setIntegral_congr_fun (φ j).open_target.measurableSet
      intro z hz
      dsimp only
      rw [chartDbar_apply, originalLineCoefficient_dbar L g j hz]
    _ = _ := he

theorem plumbingSpinChart_dbar_mem_adjointDomain :
    complexFibreLineL2SmoothDbar L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) H G f ∈
    (complexFibreIntegratedDbarOperator L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H).adjoint.domain := by
  apply originalSmoothPairing_mem_adjointDomain L
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H _
    (complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
      (plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j
        (plumbingSpinChartAdjointTest B τ S P e₁ e₂ he₁ he₂ hcharts j u A)))
  intro g
  exact (plumbingSpinChart_smooth_adjoint_pairing B τ S P e₁ e₂ he₁ he₂ hcharts j u A g).symm

theorem plumbingSpinChart_adjoint_action :
    (complexFibreIntegratedDbarOperator L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H).adjoint
      ⟨complexFibreLineL2SmoothDbar L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) H G f,
        plumbingSpinChart_dbar_mem_adjointDomain B τ S P e₁ e₂ he₁ he₂ hcharts j u A⟩ =
    complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
      (plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j
        (plumbingSpinChartAdjointTest B τ S P e₁ e₂ he₁ he₂ hcharts j u A)) := by
  apply originalSmoothPairing_adjoint_action L
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H
  intro g
  exact (plumbingSpinChart_smooth_adjoint_pairing B τ S P e₁ e₂ he₁ he₂ hcharts j u A g).symm

end ArithCoh.Jorgenson.Degeneration.Plumbing


