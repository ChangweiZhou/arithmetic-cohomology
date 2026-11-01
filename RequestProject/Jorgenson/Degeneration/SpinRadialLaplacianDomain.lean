module

public import RequestProject.Jorgenson.Degeneration.SpinRadialResolventRange

/-! # The constructed radial Laplacian domain and symmetry

Its domain is precisely the range of the genuine resolvent, hence dense.
Its action on that range is f-Rf. Symmetry follows from the proved bounded
resolvent symmetry; no operator-domain symmetry is a premise.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => weakResolvent ℓ k hℓ
local notation "L" => closedRadialLaplacian ℓ k hℓ

theorem laplacian_resolvent_mem_graph (f : RadialL2) : (R f, f - R f) ∈ (L).graph := by
  rw [closedRadialLaplacian_graph]
  exact ⟨f, rfl⟩

theorem resolvent_mem_laplacianDomain (f : RadialL2) : R f ∈ (L).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := L) (laplacian_resolvent_mem_graph ℓ k hℓ f)

theorem closedRadialLaplacian_onResolvent (f : RadialL2) :
    L ⟨R f, resolvent_mem_laplacianDomain ℓ k hℓ f⟩ = f - R f := by
  apply (L).mem_graph_snd_inj ((L).mem_graph ⟨R f, resolvent_mem_laplacianDomain ℓ k hℓ f⟩)
    (laplacian_resolvent_mem_graph ℓ k hℓ f)
  rfl

theorem mem_laplacianDomain_iff (x : RadialL2) :
    x ∈ (L).domain ↔ ∃ f : RadialL2, R f = x := by
  constructor
  · intro hx
    obtain ⟨f, hf, _⟩ := closedRadialLaplacian_forcing ℓ k hℓ ⟨x, hx⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    exact resolvent_mem_laplacianDomain ℓ k hℓ f

theorem closedRadialLaplacian_denseDomain : Dense ((L).domain : Set RadialL2) := by
  apply (weakResolvent_denseRange ℓ k hℓ).mono
  rintro _ ⟨f, rfl⟩
  exact resolvent_mem_laplacianDomain ℓ k hℓ f

/-- The actual unbounded radial Laplacian is its own formal adjoint. -/
theorem closedRadialLaplacian_formalAdjoint : (L).IsFormalAdjoint L := by
  intro u v
  obtain ⟨f, hf, hLf⟩ := closedRadialLaplacian_forcing ℓ k hℓ u
  obtain ⟨g, hg, hLg⟩ := closedRadialLaplacian_forcing ℓ k hℓ v
  rw [hLf, hLg, ← hf, ← hg, inner_sub_left, inner_sub_right]
  exact congrArg (fun z : ℂ => z - ⟪R f, R g⟫_ℂ)
    ((weakResolvent_isSelfAdjoint ℓ k hℓ).isSymmetric f g).symm

end ArithCoh.Jorgenson.Degeneration.Spin
