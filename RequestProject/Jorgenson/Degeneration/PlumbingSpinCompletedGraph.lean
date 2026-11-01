module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinLocalGraphComparison
public import RequestProject.Jorgenson.Degeneration.CompletedLinearRangeInduction
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakAdjoint
public import Mathlib.Analysis.Normed.Operator.Extend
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
local notation "F" => plumbingSpinCentralSurfaceGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n
local notation "R" => plumbingSpinCentralRadialGraphLinear τ n

local notation "ell" => 2*Real.pi*(Real.pi / τ.logLength)
local notation "k" => Cylinder.frequency n (1/2)
local notation "hEll" => ne_of_gt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos))

local notation "C" => plumbingSpinCompletedGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
local notation "V" => plumbingSpinCompletedRadialGraph τ n

def plumbingSpinCompletedGraphInput :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] ComplexFibreLineL2 L Q G H :=
  (complexFibreIntegratedGlobalGraphInput L Q G H).comp C

def plumbingSpinCompletedGraphDbar :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] ComplexFibreFormL2 L Q H :=
  (complexFibreIntegratedGlobalGraphDerivative L Q G H).comp C

def plumbingSpinCompletedRadialInput :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] Spin.RadialL2 :=
  (Spin.graphInput ell k hEll).comp V

def plumbingSpinCompletedRadialFactor :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] Spin.RadialL2 :=
  (Spin.graphDerivative ell k hEll).comp V

theorem plumbingSpinCompletedGraphInput_mem_dbarDomain
    (u : UniformSpace.Completion (LinearMap.range R)) :
    plumbingSpinCompletedGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u ∈
      (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain :=
  complexFibreIntegratedGlobalGraphInput_mem_dbarDomain L Q G H (C u)

theorem plumbingSpinCompletedGraphDbar_action
    (u : UniformSpace.Completion (LinearMap.range R)) :
    plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨plumbingSpinCompletedGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u,
        plumbingSpinCompletedGraphInput_mem_dbarDomain B τ S P e₁ e₂ he₁ he₂ hcharts A n u⟩ =
      plumbingSpinCompletedGraphDbar B τ S P e₁ e₂ he₁ he₂ hcharts A n u :=
  complexFibreIntegratedDbarOperator_onGraph L Q G H (C u)

theorem plumbingSpinCompletedRadialInput_mem_factorDomain
    (u : UniformSpace.Completion (LinearMap.range R)) :
    plumbingSpinCompletedRadialInput τ n u ∈ (Spin.closedFactor ell k hEll).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := Spin.closedFactor ell k hEll)
    (Spin.graph_mem ell k hEll (V u))

theorem plumbingSpinCompletedRadialFactor_action
    (u : UniformSpace.Completion (LinearMap.range R)) :
    Spin.closedFactor ell k hEll
      ⟨plumbingSpinCompletedRadialInput τ n u,plumbingSpinCompletedRadialInput_mem_factorDomain τ n u⟩ =
        plumbingSpinCompletedRadialFactor τ n u := by
  apply (Spin.closedFactor ell k hEll).mem_graph_snd_inj
    ((Spin.closedFactor ell k hEll).mem_graph
      ⟨plumbingSpinCompletedRadialInput τ n u,plumbingSpinCompletedRadialInput_mem_factorDomain τ n u⟩)
    (Spin.graph_mem ell k hEll (V u)) rfl

attribute [local irreducible] plumbingSpinCentralSurfaceGraphLinear plumbingSpinCentralRadialGraphLinear

theorem plumbingSpinCompletedGraphInput_norm_sq
    (u : UniformSpace.Completion (LinearMap.range R)) :
    ‖plumbingSpinCompletedGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖ ^ 2 =
      2*Real.pi * ‖plumbingSpinCompletedRadialInput τ n u‖ ^ 2 := by
  refine completedLinearRange_induction R
    (p := fun u => ‖plumbingSpinCompletedGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖ ^ 2 =
      2*Real.pi * ‖plumbingSpinCompletedRadialInput τ n u‖ ^ 2) ?_ ?_ u
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp only [plumbingSpinCompletedGraphInput,ContinuousLinearMap.comp_apply,
      plumbingSpinCompletedGraphComparison_onRange,plumbingSpinLocalGraphComparison_onProfile,
      plumbingSpinCompletedRadialInput,plumbingSpinCompletedRadialGraph_onRange]
    exact plumbingSpinCentralGraph_input_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v

theorem plumbingSpinCompletedGraphDbar_norm_sq
    (u : UniformSpace.Completion (LinearMap.range R)) :
    ‖plumbingSpinCompletedGraphDbar B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖ ^ 2 =
      (Real.pi/2) * ‖plumbingSpinCompletedRadialFactor τ n u‖ ^ 2 := by
  refine completedLinearRange_induction R
    (p := fun u => ‖plumbingSpinCompletedGraphDbar B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖ ^ 2 =
      (Real.pi/2) * ‖plumbingSpinCompletedRadialFactor τ n u‖ ^ 2) ?_ ?_ u
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp only [plumbingSpinCompletedGraphDbar,ContinuousLinearMap.comp_apply,
      plumbingSpinCompletedGraphComparison_onRange,plumbingSpinLocalGraphComparison_onProfile,
      plumbingSpinCompletedRadialFactor,plumbingSpinCompletedRadialGraph_onRange]
    exact plumbingSpinCentralGraph_dbar_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v

theorem plumbingSpinCompletedRadialGraph_norm
    (u : UniformSpace.Completion (LinearMap.range R)) : ‖V u‖ = ‖u‖ := by
  refine completedLinearRange_induction R (p := fun u => ‖V u‖ = ‖u‖) ?_ ?_ u
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [plumbingSpinCompletedRadialGraph_onRange,UniformSpace.Completion.norm_coe]
    rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
