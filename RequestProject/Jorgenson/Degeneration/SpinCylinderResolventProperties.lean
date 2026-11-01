module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderModeResolvent

/-! # Symmetry, injectivity and dense range of the complete mode resolvent -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem modeResolvent_isSelfAdjoint : IsSelfAdjoint (modeResolvent ℓ hℓ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  exact (weakResolvent_isSelfAdjoint ℓ (frequency n (1 / 2)) hℓ).isSymmetric (f n) (g n)

theorem modeResolvent_injective : Function.Injective (modeResolvent ℓ hℓ) := by
  intro f g hfg
  apply lp.ext
  funext n
  apply weakResolvent_injective ℓ (frequency n (1 / 2)) hℓ
  exact congrArg (fun v : CylinderModeL2 => v n) hfg

theorem modeResolvent_norm_le (f : CylinderModeL2) :
    ‖modeResolvent ℓ hℓ f‖ ≤ ‖f‖ := modeResolventLinear_norm_le ℓ hℓ f

theorem modeResolvent_denseRange : DenseRange (modeResolvent ℓ hℓ) := by
  have hk : (modeResolvent ℓ hℓ).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (modeResolvent_injective ℓ hℓ)
  have hc := (modeResolvent ℓ hℓ).orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top,
    (modeResolvent_isSelfAdjoint ℓ hℓ).adjoint_eq] at hc
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hc.symm

/-- The genuine full-cylinder bounded resolvent transported through the proved unitary. -/
def cylinderResolvent : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderSeparationUnitary.toLinearIsometry.toContinuousLinearMap.comp
    ((modeResolvent ℓ hℓ).comp cylinderSeparationUnitary.symm.toLinearIsometry.toContinuousLinearMap)

theorem cylinderResolvent_apply (u : CylinderL2) :
    cylinderResolvent ℓ hℓ u =
      cylinderSeparationUnitary (modeResolvent ℓ hℓ (cylinderSeparationUnitary.symm u)) := rfl

theorem cylinderResolvent_norm_le (u : CylinderL2) :
    ‖cylinderResolvent ℓ hℓ u‖ ≤ ‖u‖ := by
  rw [cylinderResolvent_apply, LinearIsometryEquiv.norm_map]
  exact (modeResolvent_norm_le ℓ hℓ _).trans_eq (cylinderSeparationUnitary.symm.norm_map u)

theorem cylinderResolvent_injective : Function.Injective (cylinderResolvent ℓ hℓ) :=
  cylinderSeparationUnitary.injective.comp
    ((modeResolvent_injective ℓ hℓ).comp cylinderSeparationUnitary.symm.injective)

theorem cylinderResolvent_isSelfAdjoint : IsSelfAdjoint (cylinderResolvent ℓ hℓ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hleft := cylinderSeparationUnitary.inner_map_map
    (modeResolvent ℓ hℓ (cylinderSeparationUnitary.symm u))
    (cylinderSeparationUnitary.symm v)
  have hright := cylinderSeparationUnitary.inner_map_map
    (cylinderSeparationUnitary.symm u)
    (modeResolvent ℓ hℓ (cylinderSeparationUnitary.symm v))
  simp only [LinearIsometryEquiv.apply_symm_apply] at hleft hright
  exact hleft.trans (((modeResolvent_isSelfAdjoint ℓ hℓ).isSymmetric _ _).trans hright.symm)

theorem cylinderResolvent_denseRange : DenseRange (cylinderResolvent ℓ hℓ) := by
  have hk : (cylinderResolvent ℓ hℓ).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (cylinderResolvent_injective ℓ hℓ)
  have hc := (cylinderResolvent ℓ hℓ).orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top,
    (cylinderResolvent_isSelfAdjoint ℓ hℓ).adjoint_eq] at hc
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hc.symm

end ArithCoh.Jorgenson.Degeneration.Spin
