module

public import RequestProject.Jorgenson.Degeneration.SpinRadialSelfAdjoint
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestLaplacian

/-! # Identification of the self-adjoint radial Laplacian with the genuine A* A

Both inclusions of the actual composite domain are proved. In particular,
the self-adjoint operator constructed through the resolvent has exactly the
geometric spin factor's Hilbert composite, with no changed domain or merely
matching formal symbol. Its nonnegative energy and original smooth-core
coefficient follow on those genuine domains.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => weakResolvent ℓ k hℓ
local notation "L" => closedRadialLaplacian ℓ k hℓ
local notation "T" => closedFactor ℓ k hℓ
local notation "G" => factorHilbertGraph ℓ k hℓ
local notation "J" => graphInput ℓ k hℓ
local notation "D" => graphDerivative ℓ k hℓ
local notation "S" => weakSolution ℓ k hℓ

/-- Every actual Laplacian-domain element lies in both genuine factor domains. -/
theorem closedRadialLaplacian_factorization (u : (L).domain) :
    ∃ hu : (u : RadialL2) ∈ (T).domain, ∃ hd : T ⟨(u : RadialL2), hu⟩ ∈ (T).adjoint.domain,
      (T).adjoint ⟨T ⟨(u : RadialL2), hu⟩, hd⟩ = L u := by
  obtain ⟨f, hf, hLf⟩ := closedRadialLaplacian_forcing ℓ k hℓ u
  obtain ⟨hT, hDT, hEq⟩ := weakLaplacian_solution ℓ k hℓ f
  have hu : (u : RadialL2) ∈ (T).domain := hf ▸ hT
  have he : T ⟨(u : RadialL2), hu⟩ = T ⟨R f, hT⟩ := congrArg T (Subtype.ext hf.symm)
  have hd : T ⟨(u : RadialL2), hu⟩ ∈ (T).adjoint.domain := he.symm ▸ hDT
  refine ⟨hu, hd, ?_⟩
  calc
    _ = (T).adjoint ⟨T ⟨R f, hT⟩, hDT⟩ := congrArg (T).adjoint (Subtype.ext he)
    _ = f - R f := hEq
    _ = _ := hLf.symm

/-- Conversely, every genuine A* A-domain element lies in the constructed domain. -/
theorem factor_composite_mem_laplacianDomain (u : (T).domain) (hd : T u ∈ (T).adjoint.domain) :
    ∃ hu : (u : RadialL2) ∈ (L).domain,
      L ⟨(u : RadialL2), hu⟩ = (T).adjoint ⟨T u, hd⟩ := by
  let f : RadialL2 := (u : RadialL2) + (T).adjoint ⟨T u, hd⟩
  have hw : WeakEquation ℓ k hℓ f (domainGraphLift ℓ k hℓ u) := by
    intro v
    change ⟪(u : RadialL2), J v⟫_ℂ + ⟪T u, D v⟫_ℂ =
      ⟪(u : RadialL2) + (T).adjoint ⟨T u, hd⟩, J v⟫_ℂ
    have ha := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ)
      ⟨T u, hd⟩ ⟨J v, graphInput_mem_domain ℓ k hℓ v⟩
    rw [closedFactor_onGraph] at ha
    rw [inner_add_left, ha]
  have hs := weakSolution_unique ℓ k hℓ f (domainGraphLift ℓ k hℓ u) hw
  have hf : R f = (u : RadialL2) := (congrArg J hs).symm
  have hu : (u : RadialL2) ∈ (L).domain := hf ▸ resolvent_mem_laplacianDomain ℓ k hℓ f
  refine ⟨hu, ?_⟩
  calc
    _ = L ⟨R f, resolvent_mem_laplacianDomain ℓ k hℓ f⟩ := congrArg L (Subtype.ext hf.symm)
    _ = f - R f := closedRadialLaplacian_onResolvent ℓ k hℓ f
    _ = _ := by rw [hf]; dsimp [f]; abel

/-- Exact equality of the constructed and geometric composite domains. -/
theorem mem_laplacianDomain_iff_composite (x : RadialL2) :
    x ∈ (L).domain ↔ ∃ hx : x ∈ (T).domain, T ⟨x, hx⟩ ∈ (T).adjoint.domain := by
  constructor
  · intro hx
    obtain ⟨hT, hD, _⟩ := closedRadialLaplacian_factorization ℓ k hℓ ⟨x, hx⟩
    exact ⟨hT, hD⟩
  · rintro ⟨hT, hD⟩
    exact (factor_composite_mem_laplacianDomain ℓ k hℓ ⟨x, hT⟩ hD).choose

/-- Nonnegative energy on the full genuine unbounded Laplacian domain. -/
theorem closedRadialLaplacian_energy (u : (L).domain) :
    ∃ hu : (u : RadialL2) ∈ (T).domain,
      (⟪L u, (u : RadialL2)⟫_ℂ).re = ‖T ⟨(u : RadialL2), hu⟩‖ ^ 2 := by
  obtain ⟨hu, hd, he⟩ := closedRadialLaplacian_factorization ℓ k hℓ u
  refine ⟨hu, ?_⟩
  have ha := LinearPMap.adjoint_isFormalAdjoint (closedFactor_denseDomain ℓ k hℓ)
    ⟨T ⟨(u : RadialL2), hu⟩, hd⟩ ⟨(u : RadialL2), hu⟩
  rw [he] at ha
  exact (congrArg Complex.re ha).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem closedRadialLaplacian_nonnegative (u : (L).domain) : 0 ≤ (⟪L u, (u : RadialL2)⟫_ℂ).re := by
  obtain ⟨hu, he⟩ := closedRadialLaplacian_energy ℓ k hℓ u
  rw [he]
  exact sq_nonneg _

end ArithCoh.Jorgenson.Degeneration.Spin
