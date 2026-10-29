module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderSmoothDomain

/-! # Exact original first-order spin energy on smooth cylinder modes -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

/-- The actual cylinder operator pairing is the original first-order spin factor pairing. -/
theorem closedCylinderLaplacian_smooth_pair (n : ℤ) (f g : RadialTest) :
    ⟪closedCylinderLaplacian ℓ hℓ
      ⟨cylinderModeEmbedding n (testL2 f), smoothMode_mem_cylinderDomain ℓ hℓ n f⟩,
        cylinderModeEmbedding n (testL2 g)⟫_ℂ =
      ⟪testL2 (testFactor ℓ (frequency n (1 / 2)) hℓ f),
        testL2 (testFactor ℓ (frequency n (1 / 2)) hℓ g)⟫_ℂ := by
  rw [closedCylinderLaplacian_onSmoothMode, cylinderModeEmbedding_inner, if_pos rfl, mul_one]
  rw [← closedRadialLaplacian_onTest]
  exact closedRadialLaplacian_core_pair ℓ (frequency n (1 / 2)) hℓ f g

/-- Exact spin energy, with no scalar quarter-threshold substituted for the spin expression. -/
theorem closedCylinderLaplacian_smooth_energy (n : ℤ) (f : RadialTest) :
    (⟪closedCylinderLaplacian ℓ hℓ
      ⟨cylinderModeEmbedding n (testL2 f), smoothMode_mem_cylinderDomain ℓ hℓ n f⟩,
        cylinderModeEmbedding n (testL2 f)⟫_ℂ).re =
      ‖testL2 (testFactor ℓ (frequency n (1 / 2)) hℓ f)‖ ^ 2 := by
  rw [closedCylinderLaplacian_smooth_pair]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

end ArithCoh.Jorgenson.Degeneration.Spin
