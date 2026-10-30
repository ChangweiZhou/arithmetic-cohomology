module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinGraphComparisonMaps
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

theorem plumbingSpinCentralGraph_bound (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖F v‖ ≤ Real.sqrt (2*Real.pi) * ‖R v‖ := by
  have he := plumbingSpinCentralGraph_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v
  have hr := Spin.graph_norm_sq ell k hEll (R v)
  have hc : 0 ≤ (3*Real.pi/2) * ‖Spin.graphDerivative ell k hEll (R v)‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hnorm : ‖F v‖ ^ 2 ≤ 2*Real.pi * ‖R v‖ ^ 2 := by
    rw [he,hr]
    nlinarith [hc]
  apply (sq_le_sq₀ (norm_nonneg (F v)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (R v)))).mp
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]
  exact hnorm

def plumbingSpinLocalGraphComparison :
    LinearMap.range R →L[ℂ] complexFibreIntegratedGlobalGraph L Q G H :=
  (F).compLeftInverse R

theorem plumbingSpinLocalGraphComparison_onProfile (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    plumbingSpinLocalGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
      ⟨R v,LinearMap.mem_range_self R v⟩ = F v :=
  LinearMap.compLeftInverse_apply_of_bdd F R
    ⟨Real.sqrt (2*Real.pi),plumbingSpinCentralGraph_bound B τ S P e₁ e₂ he₁ he₂ hcharts A n⟩ v _ rfl

def plumbingSpinCompletedGraphComparison :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] complexFibreIntegratedGlobalGraph L Q G H :=
  (plumbingSpinLocalGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n).extend
    (UniformSpace.Completion.toComplL : LinearMap.range R →L[ℂ] UniformSpace.Completion (LinearMap.range R))

def plumbingSpinCompletedRadialGraph :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] Spin.factorHilbertGraph ell k hEll :=
  (LinearMap.range R).subtypeL.extend
    (UniformSpace.Completion.toComplL : LinearMap.range R →L[ℂ] UniformSpace.Completion (LinearMap.range R))

theorem plumbingSpinCompletedGraphComparison_onRange (v : LinearMap.range R) :
    plumbingSpinCompletedGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
      (v : UniformSpace.Completion (LinearMap.range R)) =
      plumbingSpinLocalGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n v := by
  exact ContinuousLinearMap.extend_eq
    (e := (UniformSpace.Completion.toComplL : LinearMap.range R →L[ℂ] UniformSpace.Completion (LinearMap.range R)))
    (plumbingSpinLocalGraphComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n)
    UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe _) v

theorem plumbingSpinCompletedRadialGraph_onRange (v : LinearMap.range R) :
    plumbingSpinCompletedRadialGraph τ n (v : UniformSpace.Completion (LinearMap.range R)) = v.val := by
  exact ContinuousLinearMap.extend_eq
    (e := (UniformSpace.Completion.toComplL : LinearMap.range R →L[ℂ] UniformSpace.Completion (LinearMap.range R)))
    (LinearMap.range R).subtypeL
    UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe _) v

end ArithCoh.Jorgenson.Degeneration.Plumbing
