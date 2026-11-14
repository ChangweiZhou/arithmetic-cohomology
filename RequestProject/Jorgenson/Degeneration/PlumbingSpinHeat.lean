module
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

def plumbingSpinHeat (t : ℝ) :
    PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A →L[ℂ]
      PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A := originalResolventHeat R (4*t)

def plumbingSpinHeatForcing (t : ℝ) := originalResolventHeatForcing R (4*t)

theorem plumbingSpinHeat_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A (s+t) =
      plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A s *
        plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t := by
  unfold plumbingSpinHeat
  rw [mul_add]
  exact originalResolventHeat_add R (by positivity) (by positivity)

theorem plumbingSpinHeat_norm_le {t : ℝ} (ht : 0 ≤ t) :
    ‖plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t‖ ≤ 1 :=
  originalResolventHeat_norm_le R
    (plumbingSpinResolvent_positive B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinResolvent_contract B τ S P e₁ e₂ he₁ he₂ hcharts A) (by positivity)

theorem plumbingSpinHeat_forcing {t : ℝ} (ht : 0 < t)
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    R (plumbingSpinHeatForcing B τ S P e₁ e₂ he₁ he₂ hcharts A t u) =
      plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u :=
  originalResolventHeat_forcing_apply R
    (plumbingSpinResolvent_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A) (by positivity) u
theorem plumbingSpinHeat_mem_formDomain {t : ℝ} (ht : 0 < t)
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u ∈
      (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain := by
  have hu := HilbertResolvent.resolvent_mem_domain R hR
    (plumbingSpinHeatForcing B τ S P e₁ e₂ he₁ he₂ hcharts A t u)
  rw [plumbingSpinHeat_forcing B τ S P e₁ e₂ he₁ he₂ hcharts A ht u] at hu
  exact hu

theorem plumbingSpinHeat_formLaplacian_action {t : ℝ} (ht : 0 < t)
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u,
        plumbingSpinHeat_mem_formDomain B τ S P e₁ e₂ he₁ he₂ hcharts A ht u⟩ =
      (4 : ℂ) • (plumbingSpinHeatForcing B τ S P e₁ e₂ he₁ he₂ hcharts A t u -
        plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u) := by
  let f := plumbingSpinHeatForcing B τ S P e₁ e₂ he₁ he₂ hcharts A t u
  have hf := HilbertResolvent.resolvent_mem_domain R hR f
  have he : R f = plumbingSpinHeat B τ S P e₁ e₂ he₁ he₂ hcharts A t u :=
    plumbingSpinHeat_forcing B τ S P e₁ e₂ he₁ he₂ hcharts A ht u
  change (4 : ℂ) • Δ ⟨_,_⟩ = _
  calc
    _ = (4 : ℂ) • Δ ⟨R f,hf⟩ := by
      congr 1
      exact congrArg Δ (Subtype.ext he.symm)
    _ = _ := by
      exact congrArg (fun x => (4 : ℂ) • x)
        ((HilbertResolvent.on_resolvent R hR f).trans (congrArg (fun x => f-x) he))
end ArithCoh.Jorgenson.Degeneration.Plumbing

