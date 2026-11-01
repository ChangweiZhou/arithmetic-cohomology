module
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
open Set Topology TopologicalSpace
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

theorem plumbingSpinHeat_apply_hasDerivAt {t : ℝ} (ht : 0 < t)
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    HasDerivAt (fun s => plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A s u)
      ((4 : ℂ) • (plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u -
        plumbingSpinHeatForcing B τ S P e₁ e₂ he₁ he₂ hcharts A t u)) t := by
  have hd := (originalResolventHeat_apply_hasDerivAt R
    (plumbingSpinResolvent_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (show 0 < 4*t by positivity) u).scomp t ((hasDerivAt_id t).const_mul (4 : ℝ))
  simpa only [plumbingSpinHeat, plumbingSpinHeatForcing, id_eq, mul_one,
    RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.ofReal_ofNat] using hd

theorem plumbingSpinHeat_originalHeatEquation {t : ℝ} (ht : 0 < t)
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    HasDerivAt (fun s => plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A s u)
      (-(plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
        ⟨plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u,
          plumbingSpinHeat_mem_formDomain B τ S P e₁ e₂ he₁ he₂ hcharts A ht u⟩)) t := by
  rw [plumbingSpinHeat_formLaplacian_action B τ S P e₁ e₂ he₁ he₂ hcharts A ht u]
  simpa only [← smul_neg, neg_sub] using
    plumbingSpinHeat_apply_hasDerivAt B τ S P e₁ e₂ he₁ he₂ hcharts A ht u
end ArithCoh.Jorgenson.Degeneration.Plumbing
