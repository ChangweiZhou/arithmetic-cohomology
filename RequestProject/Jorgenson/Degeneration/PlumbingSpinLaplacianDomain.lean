module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinResolvent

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

theorem plumbingSpinResolvent_composite
    (f : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    ∃ hu : R f ∈ (T).domain, ∃ hd : T ⟨R f,hu⟩ ∈ (T).adjoint.domain,
      (T).adjoint ⟨T ⟨R f,hu⟩,hd⟩ = f - R f := by
  let hu := complexFibreIntegratedWeakResolvent_mem_dbarDomain L Q G H f
  have he := complexFibreIntegratedWeakResolvent_dbar L Q G H f
  change T ⟨R f,hu⟩ = _ at he
  have hd0 := complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain L Q G H f
  have hd : T ⟨R f,hu⟩ ∈ (T).adjoint.domain := he.symm ▸ hd0
  refine ⟨hu,hd,?_⟩
  exact (congrArg (T).adjoint (Subtype.ext he)).trans
    (complexFibreIntegratedWeakSolution_adjoint_derivative L Q G H f)

theorem plumbingSpinDbarLaplacian_factorization (u : (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain) :
    ∃ hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈ (T).domain,
      ∃ hd : T ⟨u,hu⟩ ∈ (T).adjoint.domain, (T).adjoint ⟨T ⟨u,hu⟩,hd⟩ = Δ u := by
  obtain ⟨f,hf,hLf⟩ := HilbertResolvent.forcing R hR u
  obtain ⟨hT,hDT,hEq⟩ := plumbingSpinResolvent_composite B τ S P e₁ e₂ he₁ he₂ hcharts A f
  have hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈ (T).domain := hf ▸ hT
  have he : T ⟨u,hu⟩ = T ⟨R f,hT⟩ := congrArg T (Subtype.ext hf.symm)
  have hd : T ⟨u,hu⟩ ∈ (T).adjoint.domain := he.symm ▸ hDT
  refine ⟨hu,hd,?_⟩
  exact (congrArg (T).adjoint (Subtype.ext he)).trans (hEq.trans hLf.symm)

theorem plumbingSpinComposite_mem_laplacianDomain
    (u : (plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A).domain)
    (hd : T u ∈ (T).adjoint.domain) :
    ∃ hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈ (Δ).domain,
      Δ ⟨u,hu⟩ = (T).adjoint ⟨T u,hd⟩ := by
  let f : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A :=
    (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) + (T).adjoint ⟨T u,hd⟩
  have hf : R f = (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :=
    (complexFibreIntegratedWeakResolvent_shiftedEquation_unique L Q G H f u hd rfl).symm
  have hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈ (Δ).domain :=
    hf ▸ HilbertResolvent.resolvent_mem_domain R hR f
  refine ⟨hu,?_⟩
  calc
    _ = Δ ⟨R f,HilbertResolvent.resolvent_mem_domain R hR f⟩ := congrArg Δ (Subtype.ext hf.symm)
    _ = f - R f := HilbertResolvent.on_resolvent R hR f
    _ = _ := by rw [hf]; dsimp [f]; abel

theorem plumbingSpinDbarLaplacian_domain_iff
    (x : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) :
    x ∈ (Δ).domain ↔ ∃ hx : x ∈ (T).domain, T ⟨x,hx⟩ ∈ (T).adjoint.domain := by
  constructor
  · intro hx
    obtain ⟨hT,hD,_⟩ := plumbingSpinDbarLaplacian_factorization B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨x,hx⟩
    exact ⟨hT,hD⟩
  · rintro ⟨hT,hD⟩
    exact (plumbingSpinComposite_mem_laplacianDomain B τ S P e₁ e₂ he₁ he₂ hcharts A ⟨x,hT⟩ hD).choose

theorem plumbingSpinDbarLaplacian_energy (u : (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain) :
    ∃ hu : (u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A) ∈ (T).domain,
      (⟪Δ u,(u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)⟫_ℂ).re = ‖T ⟨u,hu⟩‖ ^ 2 := by
  obtain ⟨hu,hd,he⟩ := plumbingSpinDbarLaplacian_factorization B τ S P e₁ e₂ he₁ he₂ hcharts A u
  refine ⟨hu,?_⟩
  have ha := LinearPMap.adjoint_isFormalAdjoint
    (plumbingSpinDbar_denseDomain B τ S P e₁ e₂ he₁ he₂ hcharts A) ⟨T ⟨u,hu⟩,hd⟩ ⟨u,hu⟩
  rw [he] at ha
  exact (congrArg Complex.re ha).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem plumbingSpinDbarLaplacian_nonnegative (u : (plumbingSpinDbarLaplacian B τ S P e₁ e₂ he₁ he₂ hcharts A).domain) :
    0 ≤ (⟪Δ u,(u : PlumbingSpinL2 B τ S P e₁ e₂ he₁ he₂ hcharts A)⟫_ℂ).re := by
  obtain ⟨hu,he⟩ := plumbingSpinDbarLaplacian_energy B τ S P e₁ e₂ he₁ he₂ hcharts A u
  rw [he]
  exact sq_nonneg _

end ArithCoh.Jorgenson.Degeneration.Plumbing
