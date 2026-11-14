module
public import RequestProject.Jorgenson.Degeneration.OriginalHeatInitial
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinHeat
public import RequestProject.Jorgenson.Degeneration.OriginalResolventHeatDerivative
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinFormLaplacian
public import RequestProject.Jorgenson.Degeneration.OriginalResolventHeat
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinLaplacianDomain
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinHodgeEnergy
public import RequestProject.Jorgenson.Degeneration.HilbertAdjointRealScaling

/-! BOTH directions of the genuine global dbar* dbar domain identification
on the SAME actual plumbing spin line and its original intrinsic L2 norm.
The constructed self-adjoint operator equals the actual unbounded composite,
including its full nonnegative energy. No domain/factorization is assumed. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped ContDiff InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "T" => plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "R" => plumbingSpinResolvent B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "Δ" => plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "hR" => plumbingSpinResolvent_injective B τ S P e₁ e₂ he₁ he₂ hcharts A
include B τ S P e₁ e₂ he₁ he₂ hcharts A

theorem plumbingSpinResolvent_denseRange : DenseRange R := by
  have hk : (R).ker = ⊥ := LinearMap.ker_eq_bot.mpr hR
  have hc := (R).orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top,
    (plumbingSpinResolvent_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A).adjoint_eq] at hc
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hc.symm

theorem plumbingSpinHeat_tendsto_initial
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    Filter.Tendsto (fun t => plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u)
      (𝓝[>] (0 : ℝ)) (𝓝 u) := by
  have htime : Filter.Tendsto (fun t : ℝ => 4*t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Tendsto (fun t : ℝ => 4*t) (𝓝[>] (0 : ℝ)) (𝓝 (4*0 : ℝ)) :=
        ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hc
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < 4*t
      have hp : 0 < t := ht
      positivity
  exact (originalHeat_tendsto_initial R
    (plumbingSpinResolvent_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinResolvent_positive B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinResolvent_contract B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinResolvent_denseRange B τ S P e₁ e₂ he₁ he₂ hcharts A) u).comp htime
end ArithCoh.Jorgenson.Degeneration.Plumbing
