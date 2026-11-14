module
public import RequestProject.Jorgenson.Degeneration.SpinCentralModeHeatCompletion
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

variable (ψ : 𝓓(Spin.centralLogStrip τ,ℂ))
    (hψ : star (Spin.radialTestBoundedContinuous (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ))) =
      Spin.radialTestBoundedContinuous (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)))
    (hψ' : star (Spin.radialTestBoundedContinuous (Spin.testDeriv (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)))) =
      Spin.radialTestBoundedContinuous (Spin.testDeriv (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ))))
    {t : ℝ} (ht : 0 < t) (u : Spin.RadialL2)

def plumbingSpinGlobalModeHeatInput :=
  plumbingSpinCompletedSecondGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n (Spin.centralModeHeatCompletion τ n ψ hψ hψ' ht u)

def plumbingSpinGlobalModeHeatOutput :=
  plumbingSpinCompletedSecondGraphOutput B τ S P e₁ e₂ he₁ he₂ hcharts A n (Spin.centralModeHeatCompletion τ n ψ hψ hψ' ht u)

theorem plumbingSpinGlobalModeHeat_mem_originalDomain :
  plumbingSpinGlobalModeHeatInput B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ hψ hψ' ht u ∈ (D).domain :=
  plumbingSpinCompletedSecondGraph_mem_originalDomain B τ S P e₁ e₂ he₁ he₂ hcharts A n (Spin.centralModeHeatCompletion τ n ψ hψ hψ' ht u)

theorem plumbingSpinGlobalModeHeat_originalAction :
  D ⟨plumbingSpinGlobalModeHeatInput B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ hψ hψ' ht u,
    plumbingSpinGlobalModeHeat_mem_originalDomain B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ hψ hψ' ht u⟩ =
    plumbingSpinGlobalModeHeatOutput B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ hψ hψ' ht u :=
  plumbingSpinCompletedSecondGraph_originalAction B τ S P e₁ e₂ he₁ he₂ hcharts A n (Spin.centralModeHeatCompletion τ n ψ hψ hψ' ht u)

theorem plumbingSpinGlobalModeHeat_input_norm_sq :
  ‖plumbingSpinGlobalModeHeatInput B τ S P e₁ e₂ he₁ he₂ hcharts A n ψ hψ hψ' ht u‖^2 =
    2*Real.pi * ‖Spin.radialBoundedMultiplier
      (Spin.radialTestBoundedContinuous (Spin.plumbingRadialTest τ (Spin.centralProfile τ ψ)))
        (Spin.radialModeHeat ell (Spin.plumbingModeLength_ne_zero τ) n t u)‖^2 := by
  have hi := congrArg (fun v : Spin.RadialL2 => ‖v‖^2)
    (Spin.centralModeHeatCompletion_input τ n ψ hψ hψ' ht u)
  exact (plumbingSpinCompletedSecondGraph_input_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n (Spin.centralModeHeatCompletion τ n ψ hψ hψ' ht u)).trans
    (congrArg (fun r : ℝ => 2*Real.pi*r) hi)
end ArithCoh.Jorgenson.Degeneration.Plumbing
