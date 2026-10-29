module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderResolventProperties
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Positivity of the genuine full-cylinder resolvent for heat functional calculus -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder
variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem modeResolvent_re_inner_nonneg (f : CylinderModeL2) :
    0 ≤ (⟪f, modeResolvent ℓ hℓ f⟫_ℂ).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  apply tsum_nonneg
  intro n
  change 0 ≤ (⟪f n, weakResolvent ℓ (frequency n (1 / 2)) hℓ (f n)⟫_ℂ).re
  rw [weakResolvent_energy]
  positivity

theorem cylinderResolvent_re_inner_nonneg (u : CylinderL2) :
    0 ≤ (⟪u, cylinderResolvent ℓ hℓ u⟫_ℂ).re := by
  have he := cylinderSeparationUnitary.inner_map_map
    (cylinderSeparationUnitary.symm u)
    (modeResolvent ℓ hℓ (cylinderSeparationUnitary.symm u))
  simp only [LinearIsometryEquiv.apply_symm_apply] at he
  rw [cylinderResolvent_apply, he]
  exact modeResolvent_re_inner_nonneg ℓ hℓ _

theorem cylinderResolvent_isPositive : (cylinderResolvent ℓ hℓ).IsPositive := by
  refine ⟨(cylinderResolvent_isSelfAdjoint ℓ hℓ).isSymmetric, ?_⟩
  intro u
  change 0 ≤ RCLike.re (inner ℂ (cylinderResolvent ℓ hℓ u) u)
  rw [inner_re_symm]
  exact cylinderResolvent_re_inner_nonneg ℓ hℓ u

theorem cylinderResolvent_opNorm_le : ‖cylinderResolvent ℓ hℓ‖ ≤ 1 := by
  apply (cylinderResolvent ℓ hℓ).opNorm_le_bound zero_le_one
  intro u
  simpa only [one_mul] using cylinderResolvent_norm_le ℓ hℓ u

end ArithCoh.Jorgenson.Degeneration.Spin
