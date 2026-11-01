module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinIntegratedNorm
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients

/-! Genuine compactly supported chart sections on the SAME plumbing spin
bundle, with exact native coordinates and original global dbar domain/action.
This supplies actual supported sections for the collar comparison. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

def plumbingSpinChartSection (j : S.ι ⊕ Unit)
    (u : 𝓓(complexFibreLineFrameTarget
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j,ℂ)) :=
  complexFibreGlobalChartTestSection
    (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j u

variable (j : S.ι ⊕ Unit)
variable (u : 𝓓(complexFibreLineFrameTarget
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "f" => plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j u

include B τ S P e₁ e₂ he₁ he₂ hcharts j u

theorem plumbingSpinChartSection_coefficient (z : ℂ) :
    complexFibreOriginalLineCoefficient L f j z = u z :=
  complexFibreOriginalLineCoefficient_supportedChartTest_self L j u z

theorem plumbingSpinChartSection_dbar_coefficient (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient L f j z = chartDbar (complexFibreLineFrameTarget L j) u z :=
  complexFibreOriginalLineDbarCoefficient_globalChartTest_self L j u z

theorem plumbingSpinChartSection_native_coordinate (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S j).source) :
    (((plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).localTriv j)
      ⟨p,plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p⟩).2 =
      u (differentialChart B τ S j p) := by
  have hh := plumbingSpinChartSection_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts j u
    (differentialChart B τ S j p)
  have ht : differentialChart B τ S j p ∈ (complexFibreLineFrameChart L j).target :=
    (differentialChart B τ S j).map_source hp
  rw [complexFibreOriginalLineCoefficient,dif_pos ht] at hh
  exact (plumbingSpinBundleSection_original_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts f j p hp).trans hh

variable (A : AtlasMetric (baseMetricChart (X := X)))

theorem plumbingSpinChartSection_mem_dbarDomain :
    complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f ∈
      (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :=
  plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f

end ArithCoh.Jorgenson.Degeneration.Plumbing
