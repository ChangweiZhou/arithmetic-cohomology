module
public import RequestProject.Jorgenson.Degeneration.SpinCentralCutoffChoice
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


theorem plumbingSpinGlobalCutoffGraph_exists
    (ψ : 𝓓(Spin.centralLogStrip τ,ℂ))
    (hψ : star (Spin.radialTestBoundedContinuous (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ))) =
      Spin.radialTestBoundedContinuous (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)))
    (hψ' : star (Spin.radialTestBoundedContinuous (Spin.testDeriv (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)))) =
      Spin.radialTestBoundedContinuous (Spin.testDeriv (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ))))
    (g : (Spin.closedRadialLaplacian ell 0 (Spin.plumbingModeLength_ne_zero τ)).graph) :
    let q := Spin.radialPotentialGraphMap ell k (Spin.plumbingModeLength_ne_zero τ)
      (Spin.radialFreeCutoffGraph ell (Spin.plumbingModeLength_ne_zero τ)
        (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)) g)
    ∃ u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n)),
      (plumbingSpinCompletedRadialSecondGraph τ n u).val = q ∧
      ‖plumbingSpinCompletedSecondGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖^2 =
        2*Real.pi*‖q.1‖^2 ∧
      ‖plumbingSpinCompletedSecondGraphOutput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖^2 =
        2*Real.pi*‖q.2‖^2 := by
  dsimp only
  let u := Spin.centralCutoffGraphCompletion τ n ψ hψ hψ' g
  have hu := Spin.centralCutoffGraphCompletion_action τ n ψ hψ hψ' g
  refine ⟨u,hu,?_,?_⟩
  · have hi := congrArg (fun p : Spin.RadialL2 × Spin.RadialL2 => ‖p.1‖^2) hu
    exact (plumbingSpinCompletedSecondGraph_input_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n u).trans
      (congrArg (fun r : ℝ => 2*Real.pi*r) hi)
  · have hi := congrArg (fun p : Spin.RadialL2 × Spin.RadialL2 => ‖p.2‖^2) hu
    exact (plumbingSpinCompletedSecondGraph_output_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n u).trans
      (congrArg (fun r : ℝ => 2*Real.pi*r) hi)
end ArithCoh.Jorgenson.Degeneration.Plumbing
