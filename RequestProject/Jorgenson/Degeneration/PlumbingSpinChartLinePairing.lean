module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartSupport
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

local instance chartLinePairMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance chartLinePairBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

theorem plumbingSpinChartLinePairing_support :
    Function.support (plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g) ⊆ (φ j).source := by
  intro p hp
  by_contra hj
  apply Function.mem_support.mp hp
  have hz : p ∉ Function.support (plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f) :=
    fun h => hj (plumbingSpinChartEnergy_support B τ S P e₁ e₂ he₁ he₂ hcharts j u A h)
  have he : plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f p = 0 := Function.notMem_support.mp hz
  have hn := plumbingSpinNativeLinePairing_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A f g p
  rw [he,zero_mul] at hn
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

theorem plumbingSpinChartLinePairing_integral :
    ⟪complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H f,
      complexFibreLineL2Embedding L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) G H g⟫_ℂ =
      ∫ z in (φ j).target, (((G).weight j z * (H).weight j z : ℝ) : ℂ) *
        star (u z) * complexFibreOriginalLineCoefficient L g j z := by
  rw [← plumbingSpinNativeLinePairing_integral B τ S P e₁ e₂ he₁ he₂ hcharts A f g]
  rw [graftedArea_spin_integral_supported B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A j
    (plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g)
    (plumbingSpinNativeLinePairing_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A f g).stronglyMeasurable
    (plumbingSpinChartLinePairing_support B τ S P e₁ e₂ he₁ he₂ hcharts j u A g)]
  apply setIntegral_congr_fun (φ j).open_target.measurableSet
  intro z hz
  dsimp only
  simp only [Complex.real_smul]
  rw [plumbingSpinNativeLinePairing_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f g j _ ((φ j).map_target hz)]
  change ((W).weight j z : ℂ) *
      (((H).weight j ((φ j) ((φ j).symm z)) : ℂ) *
        (star (complexFibreOriginalLineCoefficient L f j ((φ j) ((φ j).symm z))) *
          complexFibreOriginalLineCoefficient L g j ((φ j) ((φ j).symm z)))) = _
  rw [(φ j).right_inv hz,
    plumbingSpinChartSection_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts j u z]
  change ((G).weight j z : ℂ) * (((H).weight j z : ℂ) *
    (star (u z) * complexFibreOriginalLineCoefficient L g j z)) = _
  push_cast
  ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
