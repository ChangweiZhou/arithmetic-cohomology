module
public import RequestProject.Jorgenson.Degeneration.SpinCentralGaussianGraph
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinSecondGraphMaps
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianCore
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


def plumbingSpinCentralGaussianGraph (ψ : 𝓓(Spin.centralLogStrip τ,ℂ))
    (t : ℝ) (f : Spin.RadialTest) :=
  plumbingSpinCentralSecondGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n
    (Spin.centralSmoothCutoffLogTest τ ψ (Spin.radialGaussianSmoothedTest t f)
      (Spin.radialGaussianSmoothedTest_contDiff t f))

theorem plumbingSpinCentralGaussian_input_norm_sq
    (ψ : 𝓓(Spin.centralLogStrip τ,ℂ)) {t : ℝ} (ht : 0 < t) (f : Spin.RadialTest) :
    ‖(plumbingSpinCentralGaussianGraph B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ t f).val.1‖^2 =
      2*Real.pi * ‖Spin.radialBoundedMultiplier
        (Spin.radialTestBoundedContinuous (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)))
          (Spin.radialGaussianOperator t ht (Spin.testL2 f))‖^2 := by
  rw [Spin.centralGaussianCutoff_actualTest τ ψ ht f]
  exact plumbingSpinSecondGraph_input_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n _

theorem plumbingSpinCentralGaussian_mem_originalDomain
    (ψ : 𝓓(Spin.centralLogStrip τ,ℂ)) (t : ℝ) (f : Spin.RadialTest) :
    (plumbingSpinCentralGaussianGraph B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ t f).val.1 ∈
      (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (plumbingSpinCentralGaussianGraph B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ t f).property

theorem plumbingSpinCentralGaussian_output_norm_sq
    (ψ : 𝓓(Spin.centralLogStrip τ,ℂ)) (t : ℝ) (f : Spin.RadialTest) :
    ‖(plumbingSpinCentralGaussianGraph B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ t f).val.2‖^2 =
      2*Real.pi * ‖Spin.testL2 (Spin.testAdjoint ell k (Spin.plumbingModeLength_ne_zero τ)
        (Spin.testFactor ell k (Spin.plumbingModeLength_ne_zero τ)
          (Spin.plumbingRadialTest τ (Spin.centralProfile τ
            (Spin.centralSmoothCutoffLogTest τ ψ (Spin.radialGaussianSmoothedTest t f)
              (Spin.radialGaussianSmoothedTest_contDiff t f))))))‖^2 := by
  rw [show (plumbingSpinCentralGaussianGraph B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ t f) =
    plumbingSpinCentralSecondGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n
      (Spin.centralSmoothCutoffLogTest τ ψ (Spin.radialGaussianSmoothedTest t f)
        (Spin.radialGaussianSmoothedTest_contDiff t f)) from rfl]
  rw [plumbingSpinSecondGraph_output_norm_sq]
  congr 2
  exact congrArg norm (Spin.closedRadialLaplacian_onTest ell k (Spin.plumbingModeLength_ne_zero τ) _)

end ArithCoh.Jorgenson.Degeneration.Plumbing
