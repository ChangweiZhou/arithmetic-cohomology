module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalOperator

/-! # Actual physical spin domains, action and energy under normalization -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "P" => physicalCylinderLaplacian ℓ hℓ
local notation "L" => closedCylinderLaplacian ℓ hℓ
local notation "U" => physicalSpinUnitary

def normalizePhysicalDomain (u : (P).domain) : (L).domain :=
  ⟨U (u : PhysicalCylinderL2), (physicalCylinderLaplacian_domain_iff ℓ hℓ _).mp u.property⟩

def denormalizeCylinderDomain (u : (L).domain) : (P).domain :=
  ⟨(U).symm (u : CylinderL2), (physicalCylinderLaplacian_domain_iff ℓ hℓ _).mpr
    (by simpa only [LinearIsometryEquiv.apply_symm_apply] using u.property)⟩

theorem physicalCylinderLaplacian_normalize (u : (P).domain) :
    U (P u) = L (normalizePhysicalDomain ℓ hℓ u) := by
  apply (L).mem_graph_snd_inj
    ((physicalCylinderLaplacian_graph_iff ℓ hℓ _ _).mp ((P).mem_graph u))
    ((L).mem_graph (normalizePhysicalDomain ℓ hℓ u))
  rfl

theorem physicalCylinderLaplacian_denseDomain : Dense ((P).domain : Set PhysicalCylinderL2) := by
  have hd := (U).symm.surjective.denseRange.dense_image (U).symm.continuous
    (closedCylinderLaplacian_denseDomain ℓ hℓ)
  apply hd.mono
  rintro _ ⟨u, hu, rfl⟩
  exact (denormalizeCylinderDomain ℓ hℓ ⟨u, hu⟩).property

theorem physicalCylinderLaplacian_formalAdjoint : (P).IsFormalAdjoint P := by
  intro u v
  rw [← (U).inner_map_map, ← (U).inner_map_map (u : PhysicalCylinderL2),
    physicalCylinderLaplacian_normalize, physicalCylinderLaplacian_normalize]
  exact closedCylinderLaplacian_formalAdjoint ℓ hℓ
    (normalizePhysicalDomain ℓ hℓ u) (normalizePhysicalDomain ℓ hℓ v)

/-- Nonnegative energy with the original metric-weighted physical spin L² norm. -/
theorem physicalCylinderLaplacian_nonnegative (u : (P).domain) :
    0 ≤ (⟪P u, (u : PhysicalCylinderL2)⟫_ℂ).re := by
  rw [← (U).inner_map_map, physicalCylinderLaplacian_normalize]
  exact closedCylinderLaplacian_nonnegative ℓ hℓ (normalizePhysicalDomain ℓ hℓ u)

end ArithCoh.Jorgenson.Degeneration.Spin
