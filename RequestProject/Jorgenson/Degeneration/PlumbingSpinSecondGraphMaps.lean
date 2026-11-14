module
public import RequestProject.Jorgenson.Degeneration.ClosedOperatorTestGraph
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinOriginalOperatorNorm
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

local notation "D" => plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "Dr" => Spin.closedRadialLaplacian ell k (Spin.plumbingModeLength_ne_zero τ)

def plumbingSpinCentralSecondGraphLinear :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] (D).graph :=
  originalOperatorTestGraph D
    (plumbingSpinCentralSurfaceLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n)
    (fun v => plumbingSpinChartSection_mem_formLaplacianDomain B τ S P e₁ e₂ he₁ he₂ hcharts
      (.inr ()) (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)) A)

def plumbingSpinCentralRadialSecondGraphLinear :
    𝓓(Spin.centralLogStrip τ,ℂ) →ₗ[ℂ] (Dr).graph :=
  originalOperatorTestGraph Dr (plumbingSpinCentralRadialLinear τ)
    (fun v => Spin.plumbingRadialTest_mem_originalLaplacian τ n (Spin.centralProfile τ v))

def plumbingSpinOriginalSecondGraphComplete : CompleteSpace (D).graph :=
  originalSelfAdjointGraphComplete D
    (plumbingSpinFormLaplacian_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A)

theorem plumbingSpinSecondGraph_input_norm_sq (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖(plumbingSpinCentralSecondGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v).val.1‖^2 =
      2*Real.pi * ‖(plumbingSpinCentralRadialSecondGraphLinear τ n v).val.1‖^2 :=
  plumbingSpinCentralLinear_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v

theorem plumbingSpinSecondGraph_output_norm_sq (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖(plumbingSpinCentralSecondGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n v).val.2‖^2 =
      2*Real.pi * ‖(plumbingSpinCentralRadialSecondGraphLinear τ n v).val.2‖^2 :=
  plumbingSpinCentralMode_originalOperator_norm B τ S P e₁ e₂ he₁ he₂ hcharts A n v
end ArithCoh.Jorgenson.Degeneration.Plumbing
