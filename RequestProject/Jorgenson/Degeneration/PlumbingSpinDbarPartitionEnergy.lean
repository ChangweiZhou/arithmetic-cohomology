module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDbarAreaEnergy
public import RequestProject.Jorgenson.Degeneration.ConformalAreaSupportedEnergy

/-! The native energy of each actual subordinate partition piece is integrable
and equals the original supported chart energy. All density and support laws
are produced from the SAME native bundle section, area, metric and partition. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory Filter
open scoped ContDiff ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort

-- The unchanged short continuity argument from LineL2SmoothReconstruction is
-- reused privately, avoiding its unrelated weak-Weyl reconstruction closure.
private theorem partitionWeightContinuous {M : Type} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] (L : LineAtlas M)
    (Q : ComplexFibreFiniteFramePartition L) (i : (Q).frames) : Continuous ((Q).weight i) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨j, _, hp⟩ := (Q).cover p
  let C := complexFibreLineFrameChart L j
  have hc : ContinuousAt (fun q => (Q).weight i (C.symm (C q))) p :=
    (((Q).smooth i j).continuousOn.continuousAt
      (C.open_target.mem_nhds (C.map_source hp))).comp (C.continuousAt hp)
  apply hc.congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hp] with q hq
  exact (congrArg ((Q).weight i) (C.left_inv hq)).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
local instance dbarPartitionMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance dbarPartitionBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
local instance dbarPartitionSecondCountable (B : BaseCharts X) (τ : Parameter) : SecondCountableTopology (Fiber B τ) :=
  fiberSecondCountable B τ
local instance dbarPartitionNonempty (B : BaseCharts X) (τ : Parameter) : Nonempty (Fiber B τ) :=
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

theorem plumbingSpinDbarPartitionEnergy_continuous
    (i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames) :
    Continuous (fun p => (Q).weight i p * E p) :=
  (partitionWeightContinuous L Q i).mul
    (surfaceDbarAreaEnergy_continuous L G H f)

theorem plumbingSpinDbarPartitionEnergy_support
    (i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames) :
    Function.support (fun p => (Q).weight i p * E p) ⊆ (differentialChart B τ S i.val).source := by
  intro p hp
  apply (Q).support i
  apply subset_tsupport
  apply Function.mem_support.mpr
  intro hz
  exact Function.mem_support.mp hp (by rw [hz,zero_mul])

theorem plumbingSpinDbarPartitionEnergy_coordinate
    (i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames)
    (z : ℂ) (hz : z ∈ (differentialChart B τ S i.val).target) :
    (W).weight i.val z * ((Q).weight i ((differentialChart B τ S i.val).symm z) *
      E ((differentialChart B τ S i.val).symm z)) =
        complexFibreSupportedDbarEnergyDensity L Q H f i z := by
  unfold complexFibreSupportedDbarEnergyDensity
  rw [complexFibrePartitionChartWeight_apply L Q i hz]
  change (W).weight i.val z * ((Q).weight i ((differentialChart B τ S i.val).symm z) *
    E ((differentialChart B τ S i.val).symm z)) =
      (Q).weight i ((differentialChart B τ S i.val).symm z) *
        complexFibreLineDbarEnergyDensity L H f i.val z
  calc
    _ = (Q).weight i ((differentialChart B τ S i.val).symm z) *
        ((W).weight i.val z * E ((differentialChart B τ S i.val).symm z)) := by ring
    _ = _ := by rw [plumbingSpinDbarAreaEnergy_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts A f i.val z hz]

theorem plumbingSpinDbarPartitionEnergy_integrable
    (i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames) :
    Integrable (fun p => (Q).weight i p * E p) μ := by
  have hc : Integrable (fun z => (W).weight i.val z *
      ((Q).weight i ((differentialChart B τ S i.val).symm z) * E ((differentialChart B τ S i.val).symm z)))
      (volume.restrict (differentialChart B τ S i.val).target) := by
    apply (complexFibreSupportedDbarEnergyDensity_integrable L Q H f i).restrict.congr
    filter_upwards [ae_restrict_mem (differentialChart B τ S i.val).open_target.measurableSet] with z hz
    exact (plumbingSpinDbarPartitionEnergy_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts A f i z hz).symm
  have hh := (W).area_integrable_supported_of_coordinate i.val (fun p => (Q).weight i p * E p)
    (plumbingSpinDbarPartitionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A f i).stronglyMeasurable
    (fun p => mul_nonneg ((Q).nonneg i p)
      (surfaceDbarAreaEnergy_nonneg L G H f p))
    (plumbingSpinDbarPartitionEnergy_support B τ S P e₁ e₂ he₁ he₂ hcharts A f i) hc
  change Integrable _ (plumbingSpinNativeArea B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A) at hh
  rw [plumbingSpinNativeArea_eq_graftedArea] at hh
  exact hh

theorem plumbingSpinDbarPartitionEnergy_integral
    (i : (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts).frames) :
    (∫ p, (Q).weight i p * E p ∂μ) =
      ∫ z, complexFibreSupportedDbarEnergyDensity L Q H f i z := by
  rw [graftedArea_spin_integral_supported B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A
    i.val (fun p => (Q).weight i p * E p)
    (plumbingSpinDbarPartitionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A f i).stronglyMeasurable
    (plumbingSpinDbarPartitionEnergy_support B τ S P e₁ e₂ he₁ he₂ hcharts A f i)]
  calc
    _ = ∫ z in (differentialChart B τ S i.val).target,
        complexFibreSupportedDbarEnergyDensity L Q H f i z := by
      apply setIntegral_congr_fun (differentialChart B τ S i.val).open_target.measurableSet
      intro z hz
      exact plumbingSpinDbarPartitionEnergy_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts A f i z hz
    _ = ∫ z, complexFibreSupportedDbarEnergyDensity L Q H f i z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      change z ∉ (complexFibreLineFrameChart L i.val).target at hz
      simp only [complexFibreSupportedDbarEnergyDensity,complexFibrePartitionChartWeight,if_neg hz,zero_mul]

end ArithCoh.Jorgenson.Degeneration.Plumbing
