module
public import RequestProject.Jorgenson.Degeneration.SpinPlumbingRadialTests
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
include B τ S P e₁ e₂ he₁ he₂ hcharts n v A

theorem plumbingSpinCentralMode_radialHilbert_norm_sq :
    ‖complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖ ^ 2 =
      2 * Real.pi * ‖Spin.testL2 (Spin.plumbingRadialTest τ (Spin.centralProfile τ v))‖ ^ 2 := by
  rw [plumbingSpinCentralMode_radial_norm_sq,Spin.radialTest_norm_sq_integral]
  rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
