module
public import RequestProject.Jorgenson.Degeneration.SurfaceDbarAreaEnergy
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinPartitionEnergy

/-! Original global dbar form energy as an intrinsic scalar against the SAME
actual native grafted area; the area coefficient is canceled by its true chart law. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory Filter
open scoped ContDiff ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
local instance dbarAreaMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance dbarAreaBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
local instance dbarAreaSecondCountable (B : BaseCharts X) (τ : Parameter) : SecondCountableTopology (Fiber B τ) :=
  fiberSecondCountable B τ
local instance dbarAreaNonempty (B : BaseCharts X) (τ : Parameter) : Nonempty (Fiber B τ) :=
  ⟨neckInclusion B τ τ.neck_nonempty.some⟩
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (f : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f
local notation "W" => plumbingSpinAtlasMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A
local notation "μ" => graftedArea B τ (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A
include A f

theorem plumbingSpinDbarAreaEnergy_coordinate (i : S.ι ⊕ Unit) (z : ℂ)
    (hz : z ∈ (differentialChart B τ S i).target) :
    (W).weight i z * E ((differentialChart B τ S i).symm z) =
      complexFibreLineDbarEnergyDensity L H f i z := by
  have hp := (differentialChart B τ S i).map_target hz
  rw [surfaceDbarAreaEnergy_chart L G H f i _ hp]
  change (W).weight i z * lineDbarAreaDensity L G H f i
    ((differentialChart B τ S i) ((differentialChart B τ S i).symm z)) = _
  rw [(differentialChart B τ S i).right_inv hz]
  change (W).weight i z * (complexFibreLineDbarEnergyDensity L H f i z / (W).weight i z) = _
  field_simp [((W).positive i z hz).ne']

end ArithCoh.Jorgenson.Degeneration.Plumbing
