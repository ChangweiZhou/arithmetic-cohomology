module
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

/-- Positive operator normalized to the produced geometric Hodge quadratic
energy. Full identification with the paper's geometric operator is subsequent. -/
def plumbingSpinFormLaplacian :
    PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A →ₗ.[ℂ]
      PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A := (4 : ℂ) • Δ

theorem plumbingSpinFormLaplacian_selfAdjoint :
    IsSelfAdjoint (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
  selfAdjoint_real_smul Δ (plumbingSpinDbarLaplacian_selfAdjoint B τ S P e₁ e₂ he₁ he₂ hcharts A)
    4 (by norm_num)

theorem plumbingSpinFormLaplacian_domain_iff
    (x : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    x ∈ (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain ↔
      ∃ hx : x ∈ (T).domain, T ⟨x,hx⟩ ∈ (T).adjoint.domain :=
  plumbingSpinDbarLaplacian_domain_iff B τ S P e₁ e₂ he₁ he₂ hcharts A x

theorem plumbingSpinFormLaplacian_energy
    (u : (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain) :
    ∃ hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈ (T).domain,
      (⟪plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A u,
        (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)⟫_ℂ).re = 4 * ‖T ⟨u,hu⟩‖ ^ 2 := by
  obtain ⟨hu,he⟩ := plumbingSpinDbarLaplacian_energy B τ S P e₁ e₂ he₁ he₂ hcharts A u
  refine ⟨hu,?_⟩
  change (⟪(4 : ℂ) • Δ u,(u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)⟫_ℂ).re = _
  have hs : (⟪(4 : ℂ) • Δ u,(u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)⟫_ℂ).re =
      4 * (⟪Δ u,(u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)⟫_ℂ).re := by
    simp [inner_smul_left]
  rw [hs,he]

theorem plumbingSpinFormLaplacian_geometric_energy
    (f : ComplexFibreLineEnergySection L Q G H)
    (hf : complexFibreLineL2Embedding L Q G H f ∈
      (plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain) :
    (⟪plumbingSpinFormLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,hf⟩,
        complexFibreLineL2Embedding L Q G H f⟫_ℂ).re =
      plumbingSpinHodgeEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f := by
  obtain ⟨hu,he⟩ := plumbingSpinFormLaplacian_energy B τ S P e₁ e₂ he₁ he₂ hcharts A
    ⟨complexFibreLineL2Embedding L Q G H f,hf⟩
  rw [plumbingSpinHodgeEnergy_coefficient]
  exact he

end ArithCoh.Jorgenson.Degeneration.Plumbing
