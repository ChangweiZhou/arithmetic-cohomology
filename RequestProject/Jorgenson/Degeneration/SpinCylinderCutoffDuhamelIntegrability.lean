module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffErrorNorm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual native cutoff Duhamel forcing is integrable up to both time endpoints. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderHeatCutoffError_inverse_sqrt_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {s : ℝ} (hs : 0 < s) (φ : RadialTest) (u : CylinderL2) :
    ‖cylinderHeatCutoffErrorReal ℓ hℓ φ s u‖ ≤
      (2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ * Real.sqrt (Real.exp (-1)) * ‖u‖) *
        s ^ (-(1 / 2 : ℝ)) +
      (2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ +
        ‖radialTestBoundedContinuous (testDeriv (testDeriv φ))‖) * ‖u‖ := by
  have hC : 0 ≤ Real.exp (-1) / s + 1 / 2 := by positivity
  have hA : 0 ≤ Real.exp (-1) / s := by positivity
  have hb : Real.sqrt (Real.exp (-1) / s + 1 / 2) ≤ Real.sqrt (Real.exp (-1) / s) + 1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ Real.sqrt (Real.exp (-1) / s) + 1)).mp
    rw [Real.sq_sqrt hC]
    nlinarith [Real.sq_sqrt hA,Real.sqrt_nonneg (Real.exp (-1) / s)]
  rw [Real.sqrt_div (Real.exp_pos _).le s] at hb
  have he : 1 / Real.sqrt s = s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg hs.le,one_div]
  have hK : 0 ≤ 2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ := by positivity
  have hh := cylinderHeatCutoffError_norm ℓ hℓ hs φ u
  rw [← cylinderHeatCutoffErrorReal_positive ℓ hℓ φ hs] at hh
  calc
    _ ≤ (2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ *
        (Real.sqrt (Real.exp (-1)) / Real.sqrt s + 1) +
        ‖radialTestBoundedContinuous (testDeriv (testDeriv φ))‖) * ‖u‖ :=
      hh.trans (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hb hK) le_rfl) (norm_nonneg u))
    _ = _ := by rw [div_eq_mul_inv,← one_div,he]; ring

theorem cylinderHeat_cutoff_forcing_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest) (u : CylinderL2) :
    IntegrableOn (fun s => cylinderHeatPositiveTime ℓ hℓ (t - s)
      (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)) (Ioo 0 t) := by
  let A := 2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ * Real.sqrt (Real.exp (-1)) * ‖u‖
  let B := (2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ +
    ‖radialTestBoundedContinuous (testDeriv (testDeriv φ))‖) * ‖u‖
  have hr : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by norm_num : -1 < -(1 / 2 : ℝ)))
  have hm : ContinuousOn (fun s => cylinderHeatPositiveTime ℓ hℓ (t - s)
      (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)) (Ioo 0 t) := by
    intro s hs
    have hback := (cylinderHeatPositiveTime_continuousAt ℓ hℓ (sub_pos.mpr hs.2)).comp
      (continuousAt_const.sub continuousAt_id)
    have herr : ContinuousAt (fun r => cylinderHeatCutoffErrorReal ℓ hℓ φ r u) s :=
      (cylinderHeatCutoffErrorReal_continuousAt ℓ hℓ φ hs.1).clm_apply continuousAt_const
    exact (hback.clm_apply herr).continuousWithinAt
  apply ((hr.const_mul A).add (integrable_const B)).mono' (hm.aestronglyMeasurable measurableSet_Ioo)
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  have hh := (cylinderHeatPositiveTime ℓ hℓ (t - s)).le_opNorm
    (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)
  have hc : ‖cylinderHeatPositiveTime ℓ hℓ (t - s) (cylinderHeatCutoffErrorReal ℓ hℓ φ s u)‖ ≤
      ‖cylinderHeatCutoffErrorReal ℓ hℓ φ s u‖ :=
    hh.trans (by
      have hbnd := mul_le_mul_of_nonneg_right (cylinderHeatPositiveTime_norm_le ℓ hℓ (sub_pos.mpr hs.2).le)
        (norm_nonneg (cylinderHeatCutoffErrorReal ℓ hℓ φ s u))
      simpa only [one_mul] using hbnd)
  exact hc.trans (cylinderHeatCutoffError_inverse_sqrt_bound ℓ hℓ hs.1 φ u)

end ArithCoh.Jorgenson.Degeneration.Spin
