module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-! Reconstructed integrability of the actual half-power time kernels.
No endpoint integrability is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

private theorem intervalIntegrable_inv_sqrt (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt s)⁻¹) volume 0 b := by
  have hi := intervalIntegral.intervalIntegrable_rpow'
    (a := 0) (b := b) (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  apply hi.congr_ae
  apply ae_restrict_of_forall_mem measurableSet_uIoc
  intro s hs
  rw [uIoc_of_le hb] at hs
  change s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹
  rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]

theorem integrableOn_chartHeatTime_inv_sqrt {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
    (intervalIntegrable_inv_sqrt t ht.le)

theorem integrableOn_chartHeatTime_inv_sqrt_pair {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) (Ioo 0 t) := by
  have hcont : ContinuousOn (fun s : ℝ => (Real.sqrt (t - s))⁻¹) (uIcc 0 (t / 2)) := by
    apply continuousOn_of_forall_continuousAt
    intro s hs
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ t / 2)] at hs
    have hp : 0 < t - s := by linarith [hs.2]
    apply ContinuousAt.inv₀
    · fun_prop
    · exact (Real.sqrt_pos.2 hp).ne'
  have hleft : IntervalIntegrable
      (fun s : ℝ => (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) volume 0 (t / 2) := by
    simpa only [mul_comm] using (intervalIntegrable_inv_sqrt (t / 2) (by positivity)).mul_continuousOn hcont
  have he : t - t / 2 = t / 2 := by ring
  have hright : IntervalIntegrable
      (fun s : ℝ => (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) volume (t / 2) t := by
    simpa only [sub_sub_cancel, sub_zero, he, mul_comm] using (hleft.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1 (hleft.trans hright)

end ArithCoh.Archimedean
