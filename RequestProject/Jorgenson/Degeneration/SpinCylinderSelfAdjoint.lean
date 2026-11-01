module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderLaplacianDomain

/-! # Self-adjointness of the actual unbounded cylinder spin Laplacian

Symmetry gives L≤L*. Conversely for y in the actual adjoint domain, testing
against the proved resolvent range gives R(y+L*y)=y. Thus y lies in the
constructed original domain and Ly=L*y. Both inclusions are proved without
an assumed essential-self-adjointness or spectral theorem.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => cylinderResolvent ℓ hℓ
local notation "L" => closedCylinderLaplacian ℓ hℓ

/-- The adjoint domain is forced into the actual resolvent range. -/
theorem cylinder_adjoint_cylinderLaplacian_resolvent (y : (L).adjoint.domain) :
    R ((y : CylinderL2) + (L).adjoint y) = (y : CylinderL2) := by
  apply ext_inner_right ℂ
  intro v
  have ha := LinearPMap.adjoint_isFormalAdjoint (closedCylinderLaplacian_denseDomain ℓ hℓ)
    y ⟨R v, cylinder_resolvent_mem_laplacianDomain ℓ hℓ v⟩
  rw [closedCylinderLaplacian_onResolvent] at ha
  calc
    ⟪R ((y : CylinderL2) + (L).adjoint y), v⟫_ℂ =
        ⟪(y : CylinderL2) + (L).adjoint y, R v⟫_ℂ :=
      (cylinderResolvent_isSelfAdjoint ℓ hℓ).isSymmetric _ _
    _ = ⟪(y : CylinderL2), R v⟫_ℂ + ⟪(L).adjoint y, R v⟫_ℂ := inner_add_left _ _ _
    _ = ⟪(y : CylinderL2), R v⟫_ℂ + ⟪(y : CylinderL2), v - R v⟫_ℂ := by rw [ha]
    _ = ⟪(y : CylinderL2), v⟫_ℂ := by rw [inner_sub_right]; abel

theorem cylinder_adjoint_cylinderLaplacian_mem_domain (y : (L).adjoint.domain) : (y : CylinderL2) ∈ (L).domain := by
  rw [cylinder_mem_laplacianDomain_iff]
  exact ⟨(y : CylinderL2) + (L).adjoint y, cylinder_adjoint_cylinderLaplacian_resolvent ℓ hℓ y⟩

theorem cylinder_adjoint_cylinderLaplacian_eq (y : (L).adjoint.domain) :
    L ⟨(y : CylinderL2), cylinder_adjoint_cylinderLaplacian_mem_domain ℓ hℓ y⟩ = (L).adjoint y := by
  let f : CylinderL2 := (y : CylinderL2) + (L).adjoint y
  have hf : R f = (y : CylinderL2) := cylinder_adjoint_cylinderLaplacian_resolvent ℓ hℓ y
  calc
    _ = L ⟨R f, cylinder_resolvent_mem_laplacianDomain ℓ hℓ f⟩ :=
      congrArg L (Subtype.ext hf.symm)
    _ = f - R f := closedCylinderLaplacian_onResolvent ℓ hℓ f
    _ = (L).adjoint y := by rw [hf]; dsimp [f]; abel

/-- Self-adjointness of the constructed genuine unbounded operator. -/
theorem closedCylinderLaplacian_isSelfAdjoint : IsSelfAdjoint L := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact cylinder_adjoint_cylinderLaplacian_mem_domain ℓ hℓ ⟨x, hx⟩
    · intro x y hxy
      have hy : y = ⟨(x : CylinderL2), cylinder_adjoint_cylinderLaplacian_mem_domain ℓ hℓ x⟩ :=
        Subtype.ext hxy.symm
      rw [hy]
      exact (cylinder_adjoint_cylinderLaplacian_eq ℓ hℓ x).symm
  · exact (closedCylinderLaplacian_formalAdjoint ℓ hℓ).le_adjoint
      (closedCylinderLaplacian_denseDomain ℓ hℓ)

theorem closedCylinderLaplacian_isClosed : (L).IsClosed :=
  (closedCylinderLaplacian_isSelfAdjoint ℓ hℓ).isClosed

end ArithCoh.Jorgenson.Degeneration.Spin
