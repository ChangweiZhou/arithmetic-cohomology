module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalAction

/-! # Self-adjointness in the actual metric-weighted spin Hilbert space -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "P" => physicalCylinderLaplacian ℓ hℓ
local notation "L" => closedCylinderLaplacian ℓ hℓ
local notation "U" => physicalSpinUnitary

/-- Normalization maps the actual physical adjoint domain into the actual cylinder adjoint domain. -/
theorem physical_adjoint_normalized_domain (y : (P).adjoint.domain) :
    U (y : PhysicalCylinderL2) ∈ (L).adjoint.domain := by
  apply LinearPMap.mem_adjoint_domain_of_exists
  refine ⟨U ((P).adjoint y), ?_⟩
  intro x
  let z := denormalizeCylinderDomain ℓ hℓ x
  have hz : normalizePhysicalDomain ℓ hℓ z = x := by
    apply Subtype.ext
    change U ((U).symm (x : CylinderL2)) = (x : CylinderL2)
    exact (U).apply_symm_apply _
  have ha := LinearPMap.adjoint_isFormalAdjoint (physicalCylinderLaplacian_denseDomain ℓ hℓ) y z
  rw [← (U).inner_map_map, ← (U).inner_map_map (y : PhysicalCylinderL2),
    physicalCylinderLaplacian_normalize, hz] at ha
  simpa only [z, denormalizeCylinderDomain, LinearIsometryEquiv.apply_symm_apply] using ha

theorem physical_adjoint_mem_domain (y : (P).adjoint.domain) :
    (y : PhysicalCylinderL2) ∈ (P).domain := by
  apply (physicalCylinderLaplacian_domain_iff ℓ hℓ _).mpr
  have h := physical_adjoint_normalized_domain ℓ hℓ y
  rwa [LinearPMap.isSelfAdjoint_def.mp (closedCylinderLaplacian_isSelfAdjoint ℓ hℓ)] at h

theorem physical_adjoint_apply (y : (P).adjoint.domain) :
    (P).adjoint y = P ⟨(y : PhysicalCylinderL2), physical_adjoint_mem_domain ℓ hℓ y⟩ := by
  apply LinearPMap.adjoint_apply_eq (physicalCylinderLaplacian_denseDomain ℓ hℓ)
  intro x
  exact physicalCylinderLaplacian_formalAdjoint ℓ hℓ
    ⟨(y : PhysicalCylinderL2), physical_adjoint_mem_domain ℓ hℓ y⟩ x

/-- Both actual adjoint-domain inclusions hold for the metric-weighted spin operator. -/
theorem physicalCylinderLaplacian_isSelfAdjoint : IsSelfAdjoint P := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro x hx
      exact physical_adjoint_mem_domain ℓ hℓ ⟨x, hx⟩
    · intro x y hxy
      have hy : y = ⟨(x : PhysicalCylinderL2), physical_adjoint_mem_domain ℓ hℓ x⟩ :=
        Subtype.ext hxy.symm
      rw [hy]
      exact physical_adjoint_apply ℓ hℓ x
  · exact (physicalCylinderLaplacian_formalAdjoint ℓ hℓ).le_adjoint
      (physicalCylinderLaplacian_denseDomain ℓ hℓ)

theorem physicalCylinderLaplacian_isClosed : (P).IsClosed :=
  (physicalCylinderLaplacian_isSelfAdjoint ℓ hℓ).isClosed

end ArithCoh.Jorgenson.Degeneration.Spin
