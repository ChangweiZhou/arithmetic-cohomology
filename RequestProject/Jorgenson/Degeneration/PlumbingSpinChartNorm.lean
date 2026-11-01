module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartSupport
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients

/-! Genuine compactly supported chart sections on the SAME plumbing spin
bundle, with exact native coordinates and original global dbar domain/action.
This supplies actual supported sections for the collar comparison. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions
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

local instance : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "E" => plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f

theorem plumbingSpinChartEnergy_support : Function.support E ⊆ (differentialChart B τ S j).source := by
  intro p hp
  by_contra hj
  have hs : p ∉ (differentialChart B τ S j).symm '' tsupport u := by
    rintro ⟨z,hz,rfl⟩
    exact hj ((differentialChart B τ S j).map_target (u.tsupport_subset hz))
  apply Function.mem_support.mp hp
  unfold plumbingSpinSectionEnergy
  rw [plumbingSpinChartSection_zero_off B τ S P e₁ e₂ he₁ he₂ hcharts j u p hs]
  simp only [plumbingSpinBundlePointNormSq,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem plumbingSpinChartEnergy_integral :
    (∫ p, E p ∂graftedArea B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) =
    ∫ z in (differentialChart B τ S j).target,
      (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight j z *
      (plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A j z *
        Complex.normSq (u z)) := by
  rw [graftedArea_spin_integral_supported B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A j E
    (plumbingSpinSectionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A f).stronglyMeasurable
    (plumbingSpinChartEnergy_support B τ S P e₁ e₂ he₁ he₂ hcharts j u A)]
  apply setIntegral_congr_fun (differentialChart B τ S j).open_target.measurableSet
  intro z hz
  dsimp only
  rw [plumbingSpinSectionEnergy_original_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f j z hz,
    plumbingSpinChartSection_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts j u z]
  rfl

theorem plumbingSpinChartSection_norm_sq :
    ‖complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖ ^ 2 =
    ∫ z in (differentialChart B τ S j).target,
      (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight j z *
      (plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A j z *
        Complex.normSq (u z)) :=
  (plumbingSpinL2Embedding_native_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A f).trans
    (plumbingSpinChartEnergy_integral B τ S P e₁ e₂ he₁ he₂ hcharts j u A)

end ArithCoh.Jorgenson.Degeneration.Plumbing
