module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartDbarNorm
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusDbarPolarEnergy
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialMass
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckFermi
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSobolev

/-! The actual plumbing modes map into the ORIGINAL radial Hilbert space and
closed factor domain, preserving the genuine surface mass normalization. -/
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
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)
variable (A : AtlasMetric (baseMetricChart (X := X)))

local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "u" => Spin.annulusModeTest τ n (Spin.centralProfile τ v)

private theorem centralModeDbar_zero_off {z : ℂ} (hz : z ∉ tsupport u) : localDbar u z = 0 := by
  simp [localDbar,fderiv_of_notMem_tsupport ℝ hz,dbarCoefficient]

theorem plumbingSpinCentralMode_dbar_model_norm_sq :
    ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 =
      ∫ z : ℂ, Spin.neckFrameMetric τ z * Complex.normSq (localDbar u z) := by
  have hn := plumbingSpinChartDbar_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts (.inr ())
    (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A
  change ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 =
      ∫ z in (differentialChart B τ S (.inr ())).target,
        (H).weight (.inr ()) z * Complex.normSq (localDbar u z) at hn
  rw [hn]
  calc
    _ = ∫ z in (differentialChart B τ S (.inr ())).target,
        Spin.neckFrameMetric τ z * Complex.normSq (localDbar u z) := by
      apply setIntegral_congr_fun (differentialChart B τ S (.inr ())).open_target.measurableSet
      intro z hz
      dsimp only
      by_cases hs : z ∈ tsupport u
      · obtain ⟨hz,h₁,h₂⟩ := Spin.centralAnnulusMode_support τ n v hs
        change plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A (.inr ()) z * _ = _
        rw [plumbingSpinFrameMetric_central_model B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A hz h₁.le h₂.le]
      · rw [centralModeDbar_zero_off τ n v hs]
        simp
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have ht : z ∉ τ.neck := by
        change z ∉ (complexFibreLineFrameTarget L (.inr ()) : Set ℂ) at hz
        rwa [plumbingSpinNeckTarget B τ S P e₁ e₂ he₁ he₂ hcharts] at hz
      rw [centralModeDbar_zero_off τ n v (fun hs => ht ((u).tsupport_subset hs))]
      simp

end ArithCoh.Jorgenson.Degeneration.Plumbing
