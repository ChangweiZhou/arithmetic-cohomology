module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartSupport
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDbarNativePairing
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

local instance chartDbarPairMeasurable : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance chartDbarPairBorel : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "φ" => differentialChart B τ S
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

theorem plumbingSpinChartDbarPairing_support :
    Function.support (surfaceDbarAreaPairing L G H f g) ⊆ (φ j).source := by
  intro p hp
  by_contra hj
  obtain ⟨i,hi⟩ := (L).cover p
  apply Function.mem_support.mp hp
  rw [surfaceDbarAreaPairing_chart L G H f g i p hi]
  have hz := (φ i).map_source hi
  have ho : (φ i).symm ((φ i) p) ∉ (φ j).source := by rwa [(φ i).left_inv hi]
  change (((H).weight i ((φ i) p) / (G).weight i ((φ i) p) : ℝ) : ℂ) *
    (star (complexFibreOriginalLineDbarCoefficient L f i ((φ i) p)) *
      complexFibreOriginalLineDbarCoefficient L g i ((φ i) p)) = 0
  rw [plumbingSpinChartSection_dbar_zero_off B τ S P e₁ e₂ he₁ he₂ hcharts j u i _ hz ho]
  simp

theorem plumbingSpinChartDbarPairing_integral :
    ⟪complexFibreLineL2SmoothDbar L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) H G f,
      complexFibreLineL2SmoothDbar L
        (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) H G g⟫_ℂ =
      ∫ z in (φ j).target, ((H).weight j z : ℂ) *
        star (localDbar u z) * complexFibreOriginalLineDbarCoefficient L g j z := by
  rw [← plumbingSpinDbarAreaPairing_integral B τ S P e₁ e₂ he₁ he₂ hcharts A f g]
  rw [graftedArea_spin_integral_supported B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A j
    (surfaceDbarAreaPairing L G H f g)
    (surfaceDbarAreaPairing_continuous L G H f g).stronglyMeasurable
    (plumbingSpinChartDbarPairing_support B τ S P e₁ e₂ he₁ he₂ hcharts j u A g)]
  apply setIntegral_congr_fun (φ j).open_target.measurableSet
  intro z hz
  dsimp only
  simp only [Complex.real_smul]
  rw [surfaceDbarAreaPairing_chart L G H f g j _ ((φ j).map_target hz)]
  change ((W).weight j z : ℂ) *
      ((((H).weight j ((φ j) ((φ j).symm z)) /
          (G).weight j ((φ j) ((φ j).symm z)) : ℝ) : ℂ) *
        (star (complexFibreOriginalLineDbarCoefficient L f j ((φ j) ((φ j).symm z))) *
          complexFibreOriginalLineDbarCoefficient L g j ((φ j) ((φ j).symm z)))) = _
  rw [(φ j).right_inv hz,
    plumbingSpinChartSection_dbar_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts j u z,chartDbar_apply]
  change ((G).weight j z : ℂ) *
    ((((H).weight j z / (G).weight j z : ℝ) : ℂ) *
      (star (localDbar u z) * complexFibreOriginalLineDbarCoefficient L g j z)) = _
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ((G).positive j z hz).ne']

end ArithCoh.Jorgenson.Degeneration.Plumbing
