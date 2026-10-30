module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinComparisonMaps
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialDbarNorm
public import RequestProject.Jorgenson.Degeneration.SpinRadialHilbertGraph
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

variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A

variable (n : ℤ)
local notation "ell" => 2*Real.pi*(Real.pi / τ.logLength)
local notation "k" => Cylinder.frequency n (1/2)
local notation "hEll" => ne_of_gt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos))

def plumbingSpinCentralSmoothLinear :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] ComplexFibreLineEnergySection L Q G H :=
  (complexFibreGlobalChartTestSection L (.inr ())).comp
    ((plumbingSpinNeckModeTestLinear B τ S P e₁ e₂ he₁ he₂ hcharts n).comp (Spin.centralProfileLinear τ))

def plumbingSpinCentralSurfaceGraphLinear :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] complexFibreIntegratedGlobalGraph L Q G H :=
  (((complexFibreIntegratedGlobalGraphCoordinates L Q G H).comp
    (plumbingSpinCentralSmoothLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n)).codRestrict
      (complexFibreIntegratedGlobalGraph L Q G H) (fun _v =>
        (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates L Q G H)).le_topologicalClosure
          (LinearMap.mem_range_self _ _)))

def plumbingSpinCentralRadialGraphLinear :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] Spin.factorHilbertGraph ell k hEll :=
  (((WithLp.linearEquiv 2 ℂ (Spin.RadialL2 × Spin.RadialL2)).symm.toLinearMap.comp
    ((plumbingSpinCentralRadialLinear τ).prod
      (Spin.testL2Linear.comp ((Spin.testFactor ell k hEll).comp
        ((Spin.plumbingRadialTestLinear τ).comp (Spin.centralProfileLinear τ)))))).codRestrict
    (Spin.factorHilbertGraph ell k hEll) (fun v =>
      (Spin.graphOfTest ell k hEll (Spin.plumbingRadialTest τ (Spin.centralProfile τ v))).property))

include B τ S P e₁ e₂ he₁ he₂ hcharts A n

theorem plumbingSpinCentralGraph_norm_sq (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖plumbingSpinCentralSurfaceGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v‖ ^ 2 =
      2 * Real.pi * ‖Spin.graphInput ell k hEll (plumbingSpinCentralRadialGraphLinear τ n v)‖ ^ 2 +
      (Real.pi/2) * ‖Spin.graphDerivative ell k hEll (plumbingSpinCentralRadialGraphLinear τ n v)‖ ^ 2 := by
  rw [complexFibreIntegratedGlobalGraph_norm_sq]
  change ‖complexFibreLineL2Embedding L Q G H
      (plumbingSpinCentralSmoothLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v)‖ ^ 2 +
    ‖complexFibreLineL2SmoothDbar L Q H G
      (plumbingSpinCentralSmoothLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v)‖ ^ 2 = _
  have hm := plumbingSpinCentralMode_radialHilbert_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts n v A
  have hd := plumbingSpinCentralMode_dbar_radial_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts n v A
  rw [plumbingSpinDbar_onSmooth] at hd
  exact congrArg₂ (fun x y : ℝ => x+y) hm hd

theorem plumbingSpinCentralGraph_input_norm_sq (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖complexFibreIntegratedGlobalGraphInput L Q G H
      (plumbingSpinCentralSurfaceGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v)‖ ^ 2 =
      2*Real.pi * ‖Spin.graphInput ell k hEll (plumbingSpinCentralRadialGraphLinear τ n v)‖ ^ 2 :=
  plumbingSpinCentralMode_radialHilbert_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts n v A

theorem plumbingSpinCentralGraph_dbar_norm_sq (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖complexFibreIntegratedGlobalGraphDerivative L Q G H
      (plumbingSpinCentralSurfaceGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v)‖ ^ 2 =
      (Real.pi/2) * ‖Spin.graphDerivative ell k hEll (plumbingSpinCentralRadialGraphLinear τ n v)‖ ^ 2 := by
  have hd := plumbingSpinCentralMode_dbar_radial_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts n v A
  rw [plumbingSpinDbar_onSmooth] at hd
  exact hd

end ArithCoh.Jorgenson.Degeneration.Plumbing
