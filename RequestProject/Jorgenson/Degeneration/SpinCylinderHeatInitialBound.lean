module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatOperator

/-! # Quantitative initial-value control on the genuine cylinder resolvent range -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeat_resolvent_error_norm (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ‖(cylinderHeatPositiveTime ℓ hℓ t - 1) * cylinderResolvent ℓ hℓ‖ ≤ t := by
  let R := cylinderResolvent ℓ hℓ
  have hsa : IsSelfAdjoint R := cylinderResolvent_isSelfAdjoint ℓ hℓ
  have hf := (heatResolventMultiplier_contDiff ht).continuous
  have he : cfc (p := IsSelfAdjoint)
      (fun x => (heatResolventMultiplier t x - 1) * x) R =
        (cylinderHeatPositiveTime ℓ hℓ t - 1) * R := by
    rw [cfc_mul (p := IsSelfAdjoint) (fun x : ℝ => heatResolventMultiplier t x - 1)
      (fun x : ℝ => x) R (hf.sub continuous_const).continuousOn continuous_id.continuousOn,
      cfc_sub (p := IsSelfAdjoint) (heatResolventMultiplier t) (fun _ : ℝ => 1) R
        hf.continuousOn continuous_const.continuousOn,
      cfc_const_one (p := IsSelfAdjoint) ℝ R hsa, cfc_id' ℝ R hsa]
    rfl
  rw [← he]
  apply norm_cfc_le ht.le
  intro x hx
  have hb := cylinderResolvent_spectrum_bounds ℓ hℓ hx
  have hf1 := heatResolventMultiplier_bounds ht.le hb.1 hb.2
  have hw := heatResolventMultiplier_weighted_error ht.le hb.1 hb.2
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hf1.2) hb.1)]
  nlinarith [hw.2]

theorem cylinderHeat_resolvent_error (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : CylinderL2) :
    ‖cylinderHeatPositiveTime ℓ hℓ t (cylinderResolvent ℓ hℓ u) - cylinderResolvent ℓ hℓ u‖ ≤
      t * ‖u‖ := by
  change ‖((cylinderHeatPositiveTime ℓ hℓ t - 1) * cylinderResolvent ℓ hℓ) u‖ ≤ t * ‖u‖
  exact ((cylinderHeatPositiveTime ℓ hℓ t - 1) * cylinderResolvent ℓ hℓ).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right (cylinderHeat_resolvent_error_norm ℓ hℓ ht) (norm_nonneg u))

end ArithCoh.Jorgenson.Degeneration.Spin
