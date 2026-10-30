module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinChartTests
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

variable (j : S.ι ⊕ Unit)
variable (u : 𝓓(complexFibreLineFrameTarget
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "f" => plumbingSpinChartSection B τ S P e₁ e₂ he₁ he₂ hcharts j u
local notation "R" => plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
include B τ S P e₁ e₂ he₁ he₂ hcharts j u

theorem plumbingSpinChartSection_zero_off (p : Fiber B τ)
    (hp : p ∉ (differentialChart B τ S j).symm '' tsupport u) :
    plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p = 0 := by
  let C := plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂
  let i := C.indexAt p
  have hi : p ∈ (differentialChart B τ S i).source := by
    rw [← plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂]
    exact C.mem_baseSet_at p
  have ht : differentialChart B τ S i p ∈ (complexFibreLineFrameChart L i).target :=
    (differentialChart B τ S i).map_source hi
  have hh := ((f).property.1 i).choose_spec.2
    ⟨differentialChart B τ S i p,⟨ht,trivial⟩⟩
  change spinSmoothCoefficientExtension R f i (differentialChart B τ S i p) = _ at hh
  change spinSmoothCoefficientExtension R f i (differentialChart B τ S i p) = 0
  rw [hh]
  change complexFibreChartTestCoefficient L j i u (differentialChart B τ S i p) = 0
  apply complexFibreChartTestCoefficient_zero_off L j i u ht
  change (differentialChart B τ S i).symm (differentialChart B τ S i p) ∉ _
  rwa [(differentialChart B τ S i).left_inv hi]

theorem plumbingSpinChartSection_dbar_zero_off (i : S.ι ⊕ Unit) (z : ℂ)
    (hz : z ∈ (differentialChart B τ S i).target)
    (hp : (differentialChart B τ S i).symm z ∉ (differentialChart B τ S j).source) :
    complexFibreOriginalLineDbarCoefficient L f i z = 0 :=
  complexFibreOriginalLineDbarCoefficient_globalChartTest_zero_off L j i u hz hp

end ArithCoh.Jorgenson.Degeneration.Plumbing
