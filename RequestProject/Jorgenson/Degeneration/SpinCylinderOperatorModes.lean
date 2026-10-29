module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderSelfAdjoint
public import RequestProject.Jorgenson.Degeneration.SpinRadialSelfAdjoint

/-! # Identification of every cylinder operator mode with the actual radial operator -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem cylinderCoefficientL2_sub (u v : CylinderL2) (n : ℤ) :
    cylinderCoefficientL2 n (u - v) = cylinderCoefficientL2 n u - cylinderCoefficientL2 n v := by
  simp only [← cylinderSeparationUnitary_symm_apply, map_sub, lp.coeFn_sub, Pi.sub_apply]

/-- The constructed cylinder resolvent acts by the original radial resolvent in each mode. -/
theorem cylinderResolvent_coefficient (u : CylinderL2) (n : ℤ) :
    cylinderCoefficientL2 n (cylinderResolvent ℓ hℓ u) =
      weakResolvent ℓ (frequency n (1 / 2)) hℓ (cylinderCoefficientL2 n u) := by
  rw [← cylinderSeparationUnitary_symm_apply, cylinderResolvent_apply,
    LinearIsometryEquiv.symm_apply_apply, modeResolvent_apply,
    cylinderSeparationUnitary_symm_apply]
  rfl

/-- Actual domain and action compatibility, expressed in the genuine radial graph. -/
theorem closedCylinderLaplacian_mode_graph
    (u : (closedCylinderLaplacian ℓ hℓ).domain) (n : ℤ) :
    (cylinderCoefficientL2 n (u : CylinderL2),
      cylinderCoefficientL2 n (closedCylinderLaplacian ℓ hℓ u)) ∈
      (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).graph := by
  obtain ⟨f, hf, hLf⟩ := closedCylinderLaplacian_forcing ℓ hℓ u
  have hx : cylinderCoefficientL2 n (u : CylinderL2) =
      weakResolvent ℓ (frequency n (1 / 2)) hℓ (cylinderCoefficientL2 n f) := by
    rw [← hf, cylinderResolvent_coefficient]
  have hy : cylinderCoefficientL2 n (closedCylinderLaplacian ℓ hℓ u) =
      cylinderCoefficientL2 n f -
        weakResolvent ℓ (frequency n (1 / 2)) hℓ (cylinderCoefficientL2 n f) := by
    rw [hLf, cylinderCoefficientL2_sub, cylinderResolvent_coefficient]
  rw [hx, hy]
  exact laplacian_resolvent_mem_graph ℓ (frequency n (1 / 2)) hℓ _

end ArithCoh.Jorgenson.Degeneration.Spin
