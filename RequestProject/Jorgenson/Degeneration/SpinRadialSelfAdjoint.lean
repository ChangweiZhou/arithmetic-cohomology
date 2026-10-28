module

public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianDomain

/-! # Self-adjointness of the actual unbounded radial spin Laplacian

Symmetry gives L≤L*. Conversely for y in the actual adjoint domain, testing
against the proved resolvent range gives R(y+L*y)=y. Thus y lies in the
constructed original domain and Ly=L*y. Both inclusions are proved without
an assumed essential-self-adjointness or spectral theorem.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "R" => weakResolvent ℓ k hℓ
local notation "L" => closedRadialLaplacian ℓ k hℓ

/-- The adjoint domain is forced into the actual resolvent range. -/
theorem adjoint_radialLaplacian_resolvent (y : (L).adjoint.domain) :
    R ((y : RadialL2) + (L).adjoint y) = (y : RadialL2) := by
  apply ext_inner_right ℂ
  intro v
  have ha := LinearPMap.adjoint_isFormalAdjoint (closedRadialLaplacian_denseDomain ℓ k hℓ)
    y ⟨R v, resolvent_mem_laplacianDomain ℓ k hℓ v⟩
  rw [closedRadialLaplacian_onResolvent] at ha
  calc
    ⟪R ((y : RadialL2) + (L).adjoint y), v⟫_ℂ =
        ⟪(y : RadialL2) + (L).adjoint y, R v⟫_ℂ :=
      (weakResolvent_isSelfAdjoint ℓ k hℓ).isSymmetric _ _
    _ = ⟪(y : RadialL2), R v⟫_ℂ + ⟪(L).adjoint y, R v⟫_ℂ := inner_add_left _ _ _
    _ = ⟪(y : RadialL2), R v⟫_ℂ + ⟪(y : RadialL2), v - R v⟫_ℂ := by rw [ha]
    _ = ⟪(y : RadialL2), v⟫_ℂ := by rw [inner_sub_right]; abel

theorem adjoint_radialLaplacian_mem_domain (y : (L).adjoint.domain) : (y : RadialL2) ∈ (L).domain := by
  rw [mem_laplacianDomain_iff]
  exact ⟨(y : RadialL2) + (L).adjoint y, adjoint_radialLaplacian_resolvent ℓ k hℓ y⟩

theorem adjoint_radialLaplacian_eq (y : (L).adjoint.domain) :
    L ⟨(y : RadialL2), adjoint_radialLaplacian_mem_domain ℓ k hℓ y⟩ = (L).adjoint y := by
  let f : RadialL2 := (y : RadialL2) + (L).adjoint y
  have hf : R f = (y : RadialL2) := adjoint_radialLaplacian_resolvent ℓ k hℓ y
  calc
    _ = L ⟨R f, resolvent_mem_laplacianDomain ℓ k hℓ f⟩ :=
      congrArg L (Subtype.ext hf.symm)
    _ = f - R f := closedRadialLaplacian_onResolvent ℓ k hℓ f
    _ = (L).adjoint y := by rw [hf]; dsimp [f]; abel

/-- Self-adjointness of the constructed genuine unbounded operator. -/
theorem closedRadialLaplacian_isSelfAdjoint : IsSelfAdjoint L := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact adjoint_radialLaplacian_mem_domain ℓ k hℓ ⟨x, hx⟩
    · intro x y hxy
      have hy : y = ⟨(x : RadialL2), adjoint_radialLaplacian_mem_domain ℓ k hℓ x⟩ :=
        Subtype.ext hxy.symm
      rw [hy]
      exact (adjoint_radialLaplacian_eq ℓ k hℓ x).symm
  · exact (closedRadialLaplacian_formalAdjoint ℓ k hℓ).le_adjoint
      (closedRadialLaplacian_denseDomain ℓ k hℓ)

theorem closedRadialLaplacian_isClosed : (L).IsClosed :=
  (closedRadialLaplacian_isSelfAdjoint ℓ k hℓ).isClosed

end ArithCoh.Jorgenson.Degeneration.Spin
