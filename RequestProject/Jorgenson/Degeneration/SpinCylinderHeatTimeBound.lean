module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatSmoothing
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatEquation
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalHeatEquation
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform heat time control on cylinders approaching the node -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- Operator-norm time control away from zero, with no dependence on ℓ. -/
theorem cylinderHeat_time_difference_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖cylinderHeatPositiveTime ℓ hℓ t - cylinderHeatPositiveTime ℓ hℓ s‖ ≤
      (Real.exp (-1) / s) * (t - s) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun x => cylinderHeatPositiveTime ℓ hℓ x - cylinderHeatForcing ℓ hℓ x)
    (a := s) (b := t)
  · intro x hx
    exact (cylinderHeatPositiveTime_hasDerivAt ℓ hℓ (lt_of_lt_of_le hs hx.1)).hasDerivWithinAt
  · intro x hx
    rw [norm_sub_rev]
    exact (cylinderHeat_laplacian_opNorm_le ℓ hℓ (lt_of_lt_of_le hs hx.1)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le hs hx.1)
  · exact ⟨hst, le_rfl⟩

/-- The SAME quantitative smoothing bound in the original spin metric and mass measure. -/
theorem physicalCylinderHeat_laplacian_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (u : PhysicalCylinderL2) :
    ‖physicalCylinderLaplacian ℓ hℓ
      ⟨physicalCylinderHeat ℓ hℓ t u, physicalCylinderHeat_mem_domain ℓ hℓ ht u⟩‖ ≤
      (Real.exp (-1) / t) * ‖u‖ := by
  rw [physicalCylinderHeat_laplacian_action ℓ hℓ ht u, physicalSpinUnitary.symm.norm_map]
  have h := cylinderHeat_laplacian_norm_le ℓ hℓ ht (physicalSpinUnitary u)
  rw [cylinderHeat_laplacian_action ℓ hℓ ht, physicalSpinUnitary.norm_map] at h
  exact h

end ArithCoh.Jorgenson.Degeneration.Spin
