module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderResolventRange

/-! # The constructed cylinder Laplacian domain and symmetry

Its domain is precisely the range of the genuine resolvent, hence dense.
Its action on that range is f-Rf. Symmetry follows from the proved bounded
resolvent symmetry; no operator-domain symmetry is a premise.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => cylinderResolvent ℓ hℓ
local notation "L" => closedCylinderLaplacian ℓ hℓ

theorem cylinder_laplacian_resolvent_mem_graph (f : CylinderL2) : (R f, f - R f) ∈ (L).graph := by
  rw [closedCylinderLaplacian_graph]
  exact ⟨f, rfl⟩

theorem cylinder_resolvent_mem_laplacianDomain (f : CylinderL2) : R f ∈ (L).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := L) (cylinder_laplacian_resolvent_mem_graph ℓ hℓ f)

theorem closedCylinderLaplacian_onResolvent (f : CylinderL2) :
    L ⟨R f, cylinder_resolvent_mem_laplacianDomain ℓ hℓ f⟩ = f - R f := by
  apply (L).mem_graph_snd_inj ((L).mem_graph ⟨R f, cylinder_resolvent_mem_laplacianDomain ℓ hℓ f⟩)
    (cylinder_laplacian_resolvent_mem_graph ℓ hℓ f)
  rfl

theorem cylinder_mem_laplacianDomain_iff (x : CylinderL2) :
    x ∈ (L).domain ↔ ∃ f : CylinderL2, R f = x := by
  constructor
  · intro hx
    obtain ⟨f, hf, _⟩ := closedCylinderLaplacian_forcing ℓ hℓ ⟨x, hx⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    exact cylinder_resolvent_mem_laplacianDomain ℓ hℓ f

theorem closedCylinderLaplacian_denseDomain : Dense ((L).domain : Set CylinderL2) := by
  apply (cylinderResolvent_denseRange ℓ hℓ).mono
  rintro _ ⟨f, rfl⟩
  exact cylinder_resolvent_mem_laplacianDomain ℓ hℓ f

/-- The actual unbounded cylinder Laplacian is its own formal adjoint. -/
theorem closedCylinderLaplacian_formalAdjoint : (L).IsFormalAdjoint L := by
  intro u v
  obtain ⟨f, hf, hLf⟩ := closedCylinderLaplacian_forcing ℓ hℓ u
  obtain ⟨g, hg, hLg⟩ := closedCylinderLaplacian_forcing ℓ hℓ v
  rw [hLf, hLg, ← hf, ← hg, inner_sub_left, inner_sub_right]
  exact congrArg (fun z : ℂ => z - ⟪R f, R g⟫_ℂ)
    ((cylinderResolvent_isSelfAdjoint ℓ hℓ).isSymmetric f g).symm

end ArithCoh.Jorgenson.Degeneration.Spin
