module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartNorm
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests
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

local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
include B τ S P e₁ e₂ he₁ he₂ hcharts

theorem plumbingSpinNeckTarget :
    (complexFibreLineFrameTarget L (Sum.inr ()) : Set ℂ) = (τ.neck : Set ℂ) := by
  change (differentialChart B τ S (Sum.inr ())).target = _
  simp only [differentialChart,liftedChart,OpenPartialHomeomorph.lift_openEmbedding_target,
    neckDifferentialAtlas,Opens.openPartialHomeomorphSubtypeCoe_target]

def plumbingSpinNeckModeTest (n : ℤ) (v : 𝓓(Spin.annulusLogStrip τ,ℂ)) :
    𝓓(complexFibreLineFrameTarget (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ()),ℂ) where
  toFun := Spin.annulusModeTest τ n v
  contDiff' := (Spin.annulusModeTest τ n v).contDiff
  hasCompactSupport' := (Spin.annulusModeTest τ n v).hasCompactSupport
  tsupport_subset' := by
    rw [plumbingSpinNeckTarget B τ S P e₁ e₂ he₁ he₂ hcharts]
    exact (Spin.annulusModeTest τ n v).tsupport_subset

def plumbingSpinNeckModeSection (n : ℤ) (v : 𝓓(Spin.annulusLogStrip τ,ℂ)) :=
  plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts (Sum.inr ())
    (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n v)

variable (n : ℤ) (v : 𝓓(Spin.annulusLogStrip τ,ℂ))
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n v
include n v

theorem plumbingSpinNeckMode_coefficient (z : ℂ) :
    complexFibreOriginalLineCoefficient L f (Sum.inr ()) z = Spin.annulusModeTest τ n v z :=
  plumbingSpinChartSection_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts (Sum.inr ())
    (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n v) z

theorem plumbingSpinNeckMode_logPullback (w : ℂ) :
    Spin.logCoefficient (complexFibreOriginalLineCoefficient L f (Sum.inr ())) w =
      Spin.complexModeCoefficient n v w := by
  have hh : complexFibreOriginalLineCoefficient L f (Sum.inr ()) = Spin.annulusModeTest τ n v := by
    funext z
    exact plumbingSpinNeckMode_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts n v z
  rw [hh]
  exact Spin.annulusModeTest_logPullback τ n v w

def plumbingSpinNeckModeNativeCoordinate (z : ℂ) : ℂ :=
  (((plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).localTriv (Sum.inr ()))
    ⟨(differentialChart B τ S (Sum.inr ())).symm z,
      plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f
        ((differentialChart B τ S (Sum.inr ())).symm z)⟩).2

theorem plumbingSpinNeckModeNativeCoordinate_eq (z : ℂ) (hz : z ∈ τ.neck) :
    plumbingSpinNeckModeNativeCoordinate B τ S P e₁ e₂ he₁ he₂ hcharts n v z =
      Spin.annulusModeTest τ n v z := by
  have ht : z ∈ (differentialChart B τ S (Sum.inr ())).target := by
    change z ∈ (complexFibreLineFrameTarget L (Sum.inr ()) : Set ℂ)
    rwa [plumbingSpinNeckTarget B τ S P e₁ e₂ he₁ he₂ hcharts]
  have hh := plumbingSpinChartSection_native_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts (Sum.inr ())
    (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n v)
    ((differentialChart B τ S (Sum.inr ())).symm z)
    ((differentialChart B τ S (Sum.inr ())).map_target ht)
  rw [(differentialChart B τ S (Sum.inr ())).right_inv ht] at hh
  exact hh

theorem plumbingSpinNeckMode_native_logPullback (w : ℂ) (hw : Complex.exp w ∈ τ.neck) :
    plumbingSpinNeckModeNativeCoordinate B τ S P e₁ e₂ he₁ he₂ hcharts n v (Complex.exp w) *
      Spin.logHalfFrame w = Spin.complexModeCoefficient n v w := by
  rw [plumbingSpinNeckModeNativeCoordinate_eq B τ S P e₁ e₂ he₁ he₂ hcharts n v _ hw]
  exact Spin.annulusModeTest_logPullback τ n v w

variable (A : AtlasMetric (baseMetricChart (X := X)))

theorem plumbingSpinNeckMode_mem_dbarDomain :
    complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f ∈
      (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :=
  plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f

end ArithCoh.Jorgenson.Degeneration.Plumbing
