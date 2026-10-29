module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderOperatorIdentification
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianIdentification

/-! # Nonnegative energy on the full cylinder operator domain -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem closedCylinderLaplacian_mode_nonnegative
    (u : (closedCylinderLaplacian ℓ hℓ).domain) (n : ℤ) :
    0 ≤ (⟪cylinderCoefficientL2 n (closedCylinderLaplacian ℓ hℓ u),
      cylinderCoefficientL2 n (u : CylinderL2)⟫_ℂ).re := by
  obtain ⟨v, hv, hLv⟩ := (LinearPMap.mem_graph_iff _).mp
    (closedCylinderLaplacian_mode_graph ℓ hℓ u n)
  have hn := closedRadialLaplacian_nonnegative ℓ (frequency n (1 / 2)) hℓ v
  simpa only [hv, hLv] using hn

/-- The full, untruncated cylinder operator has nonnegative energy on its actual domain. -/
theorem closedCylinderLaplacian_nonnegative
    (u : (closedCylinderLaplacian ℓ hℓ).domain) :
    0 ≤ (⟪closedCylinderLaplacian ℓ hℓ u, (u : CylinderL2)⟫_ℂ).re := by
  have h := cylinderSeparationUnitary.symm.inner_map_map
    (closedCylinderLaplacian ℓ hℓ u) (u : CylinderL2)
  rw [← h, lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner _ _)]
  apply tsum_nonneg
  intro n
  simpa only [cylinderSeparationUnitary_symm_apply] using
    closedCylinderLaplacian_mode_nonnegative ℓ hℓ u n

end ArithCoh.Jorgenson.Degeneration.Spin
