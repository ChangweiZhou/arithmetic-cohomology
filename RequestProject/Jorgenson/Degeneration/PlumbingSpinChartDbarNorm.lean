module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartSupport
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDbarNativeNorm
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

local instance chartDbarMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance chartDbarBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

theorem plumbingSpinChartDbarAreaEnergy_support :
    Function.support E ⊆ (differentialChart B τ S j).source := by
  intro p hp
  by_contra hj
  obtain ⟨i,hi⟩ := (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts).cover p
  apply Function.mem_support.mp hp
  rw [surfaceDbarAreaEnergy_chart L G H f i p hi]
  unfold lineDbarAreaDensity complexFibreLineDbarEnergyDensity
  have hz : differentialChart B τ S i p ∈ (differentialChart B τ S i).target :=
    (differentialChart B τ S i).map_source hi
  have ho : (differentialChart B τ S i).symm (differentialChart B τ S i p) ∉
      (differentialChart B τ S j).source := by
    rwa [(differentialChart B τ S i).left_inv hi]
  change (H).weight i (differentialChart B τ S i p) *
    Complex.normSq (complexFibreOriginalLineDbarCoefficient L f i (differentialChart B τ S i p)) /
      (G).weight i (differentialChart B τ S i p) = 0
  rw [plumbingSpinChartSection_dbar_zero_off B τ S P e₁ e₂ he₁ he₂ hcharts j u i _ hz ho]
  simp

theorem plumbingSpinChartDbarAreaEnergy_integral :
    (∫ p, E p ∂graftedArea B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) =
    ∫ z in (differentialChart B τ S j).target,
      (H).weight j z * Complex.normSq (localDbar u z) := by
  rw [graftedArea_spin_integral_supported B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A j E
    (surfaceDbarAreaEnergy_continuous L G H f).stronglyMeasurable
    (plumbingSpinChartDbarAreaEnergy_support B τ S P e₁ e₂ he₁ he₂ hcharts j u A)]
  apply setIntegral_congr_fun (differentialChart B τ S j).open_target.measurableSet
  intro z hz
  dsimp only
  simp only [smul_eq_mul]
  rw [plumbingSpinDbarAreaEnergy_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts A f j z hz]
  unfold complexFibreLineDbarEnergyDensity
  rw [plumbingSpinChartSection_dbar_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts j u z,chartDbar_apply]

theorem plumbingSpinChartDbar_norm_sq :
    ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 =
      ∫ z in (differentialChart B τ S j).target,
        (H).weight j z * Complex.normSq (localDbar u z) :=
  (plumbingSpinDbar_native_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A f).trans
    (plumbingSpinChartDbarAreaEnergy_integral B τ S P e₁ e₂ he₁ he₂ hcharts j u A)

end ArithCoh.Jorgenson.Degeneration.Plumbing
