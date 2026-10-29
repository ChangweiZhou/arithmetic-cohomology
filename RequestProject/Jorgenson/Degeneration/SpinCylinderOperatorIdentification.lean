module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderOperatorModes

/-! # Exact full-domain identification with the radial spin operators -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem cylinderCoefficientL2_add (u v : CylinderL2) (n : ℤ) :
    cylinderCoefficientL2 n (u + v) = cylinderCoefficientL2 n u + cylinderCoefficientL2 n v := by
  simp only [← cylinderSeparationUnitary_symm_apply, map_add, lp.coeFn_add, Pi.add_apply]

/-- Every actual radial graph equation implies the original full cylinder graph equation. -/
theorem cylinder_mode_graph_implies_graph (u v : CylinderL2)
    (h : ∀ n : ℤ, (cylinderCoefficientL2 n u, cylinderCoefficientL2 n v) ∈
      (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).graph) :
    (u, v) ∈ (closedCylinderLaplacian ℓ hℓ).graph := by
  have hr : cylinderResolvent ℓ hℓ (u + v) = u := by
    apply sub_eq_zero.mp
    apply cylinder_eq_zero_of_coefficients
    intro n
    rw [cylinderCoefficientL2_sub, cylinderResolvent_coefficient,
      cylinderCoefficientL2_add]
    have hn := h n
    rw [closedRadialLaplacian_graph] at hn
    obtain ⟨g, hg⟩ := hn
    have hx : weakResolvent ℓ (frequency n (1 / 2)) hℓ g = cylinderCoefficientL2 n u :=
      congrArg Prod.fst hg
    have hy : g - weakResolvent ℓ (frequency n (1 / 2)) hℓ g = cylinderCoefficientL2 n v :=
      congrArg Prod.snd hg
    have he : cylinderCoefficientL2 n u + cylinderCoefficientL2 n v = g := by
      rw [← hx, ← hy]
      abel
    rw [he, hx, sub_self]
  rw [closedCylinderLaplacian_graph]
  refine ⟨u + v, ?_⟩
  change (cylinderResolvent ℓ hℓ (u + v), (u + v) - cylinderResolvent ℓ hℓ (u + v)) = (u, v)
  rw [hr]
  ext <;> simp

/-- Exact graph equality: the full cylinder domain imposes precisely all radial mode equations. -/
theorem closedCylinderLaplacian_graph_iff (u v : CylinderL2) :
    (u, v) ∈ (closedCylinderLaplacian ℓ hℓ).graph ↔
      ∀ n : ℤ, (cylinderCoefficientL2 n u, cylinderCoefficientL2 n v) ∈
        (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).graph := by
  constructor
  · intro h n
    obtain ⟨w, hw, hLw⟩ := (LinearPMap.mem_graph_iff _).mp h
    have hm := closedCylinderLaplacian_mode_graph ℓ hℓ w n
    rwa [hw, hLw] at hm
  · exact cylinder_mode_graph_implies_graph ℓ hℓ u v

end ArithCoh.Jorgenson.Degeneration.Spin
