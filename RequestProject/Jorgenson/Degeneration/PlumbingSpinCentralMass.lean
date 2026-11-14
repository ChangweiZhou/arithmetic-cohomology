module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartNorm
public import RequestProject.Jorgenson.Degeneration.SpinCentralAnnulusTests
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckModes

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

variable (n : ℤ) (v : 𝓓(Spin.centralLogStrip τ,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "u" => Spin.annulusModeTest τ n (Spin.centralProfile τ v)
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)
variable (A : AtlasMetric (baseMetricChart (X := X)))
include B τ S P e₁ e₂ he₁ he₂ hcharts n v A

/-- The genuine global L2 norm equals the literal hyperbolic model integral;
central support is produced by the test factory, not supplied as a metric equality. -/
theorem plumbingSpinCentralMode_norm_sq :
    ‖complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖ ^ 2 =
      ∫ z in (differentialChart B τ S (.inr ())).target,
        neckModelDensity τ z * (Spin.neckFrameMetric τ z * Complex.normSq (u z)) := by
  change ‖complexFibreLineL2Embedding L _ _ _
    (plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
      (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)))‖ ^ 2 = _
  rw [plumbingSpinChartSection_norm_sq]
  apply setIntegral_congr_fun (differentialChart B τ S (.inr ())).open_target.measurableSet
  intro z hz
  dsimp only
  change (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight (.inr ()) z *
    (plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A (.inr ()) z *
      Complex.normSq (u z)) = _
  by_cases hs : z ∈ tsupport u
  · obtain ⟨hn,h₁,h₂⟩ := Spin.centralAnnulusMode_support τ n v hs
    rw [plumbingSpinAtlasMetric_neck_weight B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A hn,
      neckDensity_central τ _ _ hn h₁.le h₂.le,
      plumbingSpinFrameMetric_central_model B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A hn h₁.le h₂.le]
  · rw [image_eq_zero_of_notMem_tsupport hs]
    simp

end ArithCoh.Jorgenson.Degeneration.Plumbing
