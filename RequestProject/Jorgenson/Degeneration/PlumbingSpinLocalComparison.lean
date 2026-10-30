module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinComparisonMaps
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
local notation "F" => plumbingSpinCentralSurfaceLinear B τ S P e₁ e₂ he₁ he₂ hcharts A n
local notation "R" => plumbingSpinCentralRadialLinear τ
include B τ S P e₁ e₂ he₁ he₂ hcharts A n

theorem plumbingSpinCentralLinear_bound (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    ‖F v‖ ≤ Real.sqrt (2*Real.pi) * ‖R v‖ := by
  have he := plumbingSpinCentralLinear_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n v
  have hs := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  have heq : ‖F v‖ ^ 2 = (Real.sqrt (2*Real.pi) * ‖R v‖) ^ 2 := by
    rw [mul_pow,hs]
    exact he
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg (F v))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (R v)))).mp heq)

def plumbingSpinLocalComparison : LinearMap.range R →L[ℂ] ComplexFibreLineL2 L Q G H :=
  (F).compLeftInverse R

theorem plumbingSpinLocalComparison_onProfile (v : 𝓓(Spin.centralLogStrip τ,ℂ)) :
    plumbingSpinLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
      ⟨R v,LinearMap.mem_range_self R v⟩ = F v :=
  LinearMap.compLeftInverse_apply_of_bdd F R
    ⟨Real.sqrt (2*Real.pi),plumbingSpinCentralLinear_bound B τ S P e₁ e₂ he₁ he₂ hcharts A n⟩ v _ rfl

theorem plumbingSpinLocalComparison_norm_sq (v : LinearMap.range R) :
    ‖plumbingSpinLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n v‖ ^ 2 =
      2 * Real.pi * ‖v‖ ^ 2 := by
  obtain ⟨u,hu⟩ := v.property
  have he : v = ⟨R u,LinearMap.mem_range_self R u⟩ := Subtype.ext hu.symm
  rw [he,plumbingSpinLocalComparison_onProfile]
  exact plumbingSpinCentralLinear_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n u

def plumbingSpinCompletedLocalComparison :
    UniformSpace.Completion (LinearMap.range R) →L[ℂ] ComplexFibreLineL2 L Q G H :=
  (plumbingSpinLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n).extend
    (UniformSpace.Completion.toComplL : LinearMap.range R →L[ℂ] UniformSpace.Completion (LinearMap.range R))

theorem plumbingSpinCompletedLocalComparison_onRange (v : LinearMap.range R) :
    plumbingSpinCompletedLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n
      (v : UniformSpace.Completion (LinearMap.range R)) =
      plumbingSpinLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n v := by
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) v

theorem plumbingSpinCompletedLocalComparison_norm_sq
    (v : UniformSpace.Completion (LinearMap.range R)) :
    ‖plumbingSpinCompletedLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n v‖ ^ 2 =
      2 * Real.pi * ‖v‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on
    (p := fun u => ‖plumbingSpinCompletedLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n u‖ ^ 2 =
      2 * Real.pi * ‖u‖ ^ 2) v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro u
    rw [plumbingSpinCompletedLocalComparison_onRange,UniformSpace.Completion.norm_coe]
    exact plumbingSpinLocalComparison_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n u

theorem plumbingSpinCompletedLocalComparison_injective :
    Function.Injective (plumbingSpinCompletedLocalComparison B τ S P e₁ e₂ he₁ he₂ hcharts A n) := by
  intro u v huv
  have he := plumbingSpinCompletedLocalComparison_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A n (u-v)
  rw [map_sub,huv,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have hs : ‖u-v‖ ^ 2 = 0 := (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hn : ‖u-v‖ = 0 := (sq_eq_zero_iff).mp hs
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end ArithCoh.Jorgenson.Degeneration.Plumbing
