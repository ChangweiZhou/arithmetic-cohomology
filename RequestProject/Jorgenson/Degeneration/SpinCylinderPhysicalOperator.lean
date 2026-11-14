module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderCoverSections
public import RequestProject.Jorgenson.Degeneration.SpinCylinderEnergy

/-! # The actual cylinder operator on metric-weighted spin coefficients -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

/-- Pull back the actual operator graph through the explicitly normalized spin unitary. -/
def physicalCylinderRelation : Submodule ℂ (PhysicalCylinderL2 × PhysicalCylinderL2) :=
  (closedCylinderLaplacian ℓ hℓ).graph.comap
    (physicalSpinUnitary.toLinearMap.prodMap physicalSpinUnitary.toLinearMap)

theorem physicalCylinderRelation_zero (p : PhysicalCylinderL2 × PhysicalCylinderL2)
    (hp : p ∈ physicalCylinderRelation ℓ hℓ) (h0 : p.1 = 0) : p.2 = 0 := by
  change (physicalSpinUnitary p.1, physicalSpinUnitary p.2) ∈
    (closedCylinderLaplacian ℓ hℓ).graph at hp
  apply physicalSpinUnitary.injective
  simpa only [map_zero] using
    (closedCylinderLaplacian ℓ hℓ).graph_fst_eq_zero_snd hp (by rw [h0, map_zero])

def physicalCylinderLaplacian : PhysicalCylinderL2 →ₗ.[ℂ] PhysicalCylinderL2 :=
  (physicalCylinderRelation ℓ hℓ).toLinearPMap

theorem physicalCylinderLaplacian_graph :
    (physicalCylinderLaplacian ℓ hℓ).graph = physicalCylinderRelation ℓ hℓ :=
  Submodule.toLinearPMap_graph_eq _ (physicalCylinderRelation_zero ℓ hℓ)

/-- Exact original-domain and action identification, with no assumed geometric operator. -/
theorem physicalCylinderLaplacian_graph_iff (u v : PhysicalCylinderL2) :
    (u, v) ∈ (physicalCylinderLaplacian ℓ hℓ).graph ↔
      (physicalSpinUnitary u, physicalSpinUnitary v) ∈
        (closedCylinderLaplacian ℓ hℓ).graph := by
  rw [physicalCylinderLaplacian_graph]
  rfl

theorem physicalCylinderLaplacian_domain_iff (u : PhysicalCylinderL2) :
    u ∈ (physicalCylinderLaplacian ℓ hℓ).domain ↔
      physicalSpinUnitary u ∈ (closedCylinderLaplacian ℓ hℓ).domain := by
  constructor
  · intro hu
    exact LinearPMap.mem_domain_of_mem_graph
      ((physicalCylinderLaplacian_graph_iff ℓ hℓ _ _).mp
        ((physicalCylinderLaplacian ℓ hℓ).mem_graph ⟨u, hu⟩))
  · intro hu
    apply LinearPMap.mem_domain_of_mem_graph (f := physicalCylinderLaplacian ℓ hℓ)
    apply (physicalCylinderLaplacian_graph_iff ℓ hℓ u
      (physicalSpinUnitary.symm (closedCylinderLaplacian ℓ hℓ ⟨physicalSpinUnitary u, hu⟩))).mpr
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (closedCylinderLaplacian ℓ hℓ).mem_graph ⟨physicalSpinUnitary u, hu⟩

end ArithCoh.Jorgenson.Degeneration.Spin
