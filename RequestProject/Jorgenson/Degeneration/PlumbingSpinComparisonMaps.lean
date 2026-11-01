module
public import RequestProject.Jorgenson.Degeneration.SpinPlumbingTestMaps
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialDomain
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
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts

def plumbingSpinNeckModeTestLinear (n : ℤ) :
    𝓓(Spin.annulusLogStrip τ,ℂ) →ₗ[ℂ] 𝓓(complexFibreLineFrameTarget L (.inr ()),ℂ) where
  toFun := plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n
  map_add' v w := by
    ext z
    exact congrArg (fun t : 𝓓(τ.neck,ℂ) => t z) ((Spin.annulusModeTestLinear τ n).map_add v w)
  map_smul' c v := by
    ext z
    exact congrArg (fun t : 𝓓(τ.neck,ℂ) => t z) ((Spin.annulusModeTestLinear τ n).map_smul c v)

variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A

def plumbingSpinCentralSurfaceLinear (n : ℤ) :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] ComplexFibreLineL2 L Q G H :=
  (complexFibreLineL2Embedding L Q G H).toLinearMap.comp
    ((complexFibreGlobalChartTestSection L (.inr ())).comp
      ((plumbingSpinNeckModeTestLinear B τ S P e₁ e₂ he₁ he₂ hcharts n).comp
        (Spin.centralProfileLinear τ)))

def plumbingSpinCentralRadialLinear :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] Spin.RadialL2 :=
  Spin.testL2Linear.comp ((Spin.plumbingRadialTestLinear τ).comp (Spin.centralProfileLinear τ))

include B τ S P e₁ e₂ he₁ he₂ hcharts A

theorem plumbingSpinCentralLinear_norm_sq (n : ℤ) (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖plumbingSpinCentralSurfaceLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v‖ ^ 2 =
      2 * Real.pi * ‖plumbingSpinCentralRadialLinear τ v‖ ^ 2 :=
  plumbingSpinCentralMode_radialHilbert_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts n v A

theorem plumbingSpinCentralLinear_sub_norm_sq (n : ℤ) (v w : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖plumbingSpinCentralSurfaceLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v -
      plumbingSpinCentralSurfaceLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n w‖ ^ 2 =
      2 * Real.pi * ‖plumbingSpinCentralRadialLinear τ v - plumbingSpinCentralRadialLinear τ w‖ ^ 2 := by
  simpa only [map_sub] using
    plumbingSpinCentralLinear_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n (v-w)

end ArithCoh.Jorgenson.Degeneration.Plumbing
