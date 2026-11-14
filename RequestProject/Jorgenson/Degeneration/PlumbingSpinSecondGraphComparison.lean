module
public import RequestProject.Jorgenson.Degeneration.OriginalGraphProjections
public import RequestProject.Jorgenson.Degeneration.CompletedLinearRangeInduction
public import RequestProject.Jorgenson.Degeneration.OriginalCompletionExtension
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinSecondGraphMaps
public import Mathlib.Analysis.Normed.Module.Completion

public import RequestProject.Jorgenson.Degeneration.OperatorGraphNormBound
public import Mathlib.Analysis.Normed.Operator.Extend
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

local notation "FS" => plumbingSpinCentralSecondGraphLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n
local notation "RS" => plumbingSpinCentralRadialSecondGraphLinear τ n
local instance secondComparisonComplete : CompleteSpace (D).graph :=
  plumbingSpinOriginalSecondGraphComplete B τ S P e₁ e₂ he₁ he₂ hcharts A

theorem plumbingSpinSecondGraph_bound (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖FS v‖ ≤ Real.sqrt (2*Real.pi) * ‖RS v‖ :=
  originalGraph_norm_bound (FS v).val (RS v).val (2*Real.pi) (by positivity)
    (plumbingSpinSecondGraph_input_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v)
    (plumbingSpinSecondGraph_output_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v)

def plumbingSpinLocalSecondGraphComparison : LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n) →L[ℂ] (D).graph :=
  (FS).compLeftInverse RS

theorem plumbingSpinLocalSecondGraphComparison_onProfile (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    plumbingSpinLocalSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
      ⟨RS v,LinearMap.mem_range_self RS v⟩ = FS v :=
  LinearMap.compLeftInverse_apply_of_bdd FS RS
    ⟨Real.sqrt (2*Real.pi),plumbingSpinSecondGraph_bound B τ S P e₁ e₂ he₁ he₂ hcharts A n⟩ v _ rfl

local instance secondRangeNormed : NormedAddCommGroup (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n)) := inferInstance

local instance secondRangeSpace : NormedSpace ℂ (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n)) := inferInstance

def plumbingSpinCompletedSecondGraphComparison :=
  originalCompletionExtension
    (plumbingSpinLocalSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n)
theorem plumbingSpinCompletedSecondGraphComparison_agrees
    (v : LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n)) :
    plumbingSpinCompletedSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
      (v : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) =
      plumbingSpinLocalSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n v :=
  originalCompletionExtension_agrees _ v

local instance radialSecondGraphComplete : CompleteSpace (Dr).graph :=
  originalSelfAdjointGraphComplete Dr
    (Spin.closedRadialLaplacian_isSelfAdjoint ell k (Spin.plumbingModeLength_ne_zero τ))

def plumbingSpinCompletedRadialSecondGraph :=
  originalCompletionExtension (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n)).subtypeL
theorem plumbingSpinCompletedRadialSecondGraph_agrees
    (v : LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n)) :
    plumbingSpinCompletedRadialSecondGraph τ n
      (v : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) = v.val :=
  originalCompletionExtension_agrees _ v

def plumbingSpinCompletedSecondGraphOutput :=
  (originalGraphOutput D).comp
    (plumbingSpinCompletedSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n)

def plumbingSpinCompletedRadialSecondGraphOutput :=
  (originalGraphOutput Dr).comp (plumbingSpinCompletedRadialSecondGraph τ n)

theorem plumbingSpinCompletedSecondGraph_output_norm_sq
    (u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) :
    ‖plumbingSpinCompletedSecondGraphOutput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖^2 =
      2*Real.pi * ‖plumbingSpinCompletedRadialSecondGraphOutput τ n u‖^2 := by
  refine completedLinearRange_induction (plumbingSpinCentralRadialSecondGraphLinear τ n)
    (p := fun u =>
      ‖plumbingSpinCompletedSecondGraphOutput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖^2 =
        2*Real.pi * ‖plumbingSpinCompletedRadialSecondGraphOutput τ n u‖^2) ?_ ?_ u
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp only [plumbingSpinCompletedSecondGraphOutput, ContinuousLinearMap.comp_apply,
      plumbingSpinCompletedSecondGraphComparison_agrees,
      plumbingSpinLocalSecondGraphComparison_onProfile,
      plumbingSpinCompletedRadialSecondGraphOutput, plumbingSpinCompletedRadialSecondGraph_agrees,
      originalGraphOutput_apply]
    exact plumbingSpinSecondGraph_output_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v
def plumbingSpinCompletedSecondGraphInput :=
  (originalGraphInput D).comp
    (plumbingSpinCompletedSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n)

def plumbingSpinCompletedRadialSecondGraphInput :=
  (originalGraphInput Dr).comp (plumbingSpinCompletedRadialSecondGraph τ n)

theorem plumbingSpinCompletedSecondGraph_input_norm_sq
    (u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) :
    ‖plumbingSpinCompletedSecondGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖^2 =
      2*Real.pi * ‖plumbingSpinCompletedRadialSecondGraphInput τ n u‖^2 := by
  refine completedLinearRange_induction (plumbingSpinCentralRadialSecondGraphLinear τ n)
    (p := fun u =>
      ‖plumbingSpinCompletedSecondGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖^2 =
        2*Real.pi * ‖plumbingSpinCompletedRadialSecondGraphInput τ n u‖^2) ?_ ?_ u
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp only [plumbingSpinCompletedSecondGraphInput, ContinuousLinearMap.comp_apply,
      plumbingSpinCompletedSecondGraphComparison_agrees,
      plumbingSpinLocalSecondGraphComparison_onProfile,
      plumbingSpinCompletedRadialSecondGraphInput, plumbingSpinCompletedRadialSecondGraph_agrees,
      originalGraphInput_apply]
    exact plumbingSpinSecondGraph_input_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v

theorem plumbingSpinCompletedSecondGraph_mem_originalDomain
    (u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) :
    plumbingSpinCompletedSecondGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u ∈ (D).domain :=
  originalGraphInput_mem_domain D
    (plumbingSpinCompletedSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n u)

theorem plumbingSpinCompletedSecondGraph_originalAction
    (u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) :
    D ⟨plumbingSpinCompletedSecondGraphInput B τ S P e₁ e₂ he₁ he₂ hcharts A n u,
      plumbingSpinCompletedSecondGraph_mem_originalDomain B τ S P e₁ e₂ he₁ he₂ hcharts A n u⟩ =
      plumbingSpinCompletedSecondGraphOutput B τ S P e₁ e₂ he₁ he₂ hcharts A n u :=
  originalGraph_action D
    (plumbingSpinCompletedSecondGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n u)

theorem plumbingSpinCompletedRadialSecondGraph_mem_originalDomain
    (u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) :
    plumbingSpinCompletedRadialSecondGraphInput τ n u ∈ (Dr).domain :=
  originalGraphInput_mem_domain Dr
    (plumbingSpinCompletedRadialSecondGraph τ n u)

theorem plumbingSpinCompletedRadialSecondGraph_originalAction
    (u : UniformSpace.Completion (LinearMap.range (plumbingSpinCentralRadialSecondGraphLinear τ n))) :
    Dr ⟨plumbingSpinCompletedRadialSecondGraphInput τ n u,
      plumbingSpinCompletedRadialSecondGraph_mem_originalDomain τ n u⟩ =
      plumbingSpinCompletedRadialSecondGraphOutput τ n u :=
  originalGraph_action Dr
    (plumbingSpinCompletedRadialSecondGraph τ n u)
end ArithCoh.Jorgenson.Degeneration.Plumbing
