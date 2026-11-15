import RequestProject.FaltingsTalk.DiskBoundReal
import RequestProject.FaltingsTalk.DiskBergmanPoint

/-! # Faltings talk §3, M4b: the Bergman kernel against `log(r/|u|)` on `|u| < r`

`lintegral_ball_bergmanLog`: `∫_{|u|<r} log(r/|u|) / (π(1 − |u|²)²) dx dy = −½ log(1 − r²)`,
by polar coordinates and `integral_diskBergmanKernel`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Real
open scoped ENNReal

namespace ArithCoh.FaltingsTalk

/-- The radial profile `s ↦ s · log(r/s) / (π (1 − s²)²)`. -/
def bergmanLogProfile (r s : ℝ) : ℝ := s * Real.log (r / s) / (π * (1 - s ^ 2) ^ 2)

theorem bergmanLogProfile_integrableOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (bergmanLogProfile r) (Ioo 0 r) := by
  have hden : ∀ s ∈ Icc (0 : ℝ) r, π * (1 - s ^ 2) ^ 2 ≠ 0 := by
    intro s hs
    have : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    exact mul_ne_zero pi_ne_zero (pow_ne_zero 2 this)
  have hc : ContinuousOn (fun s : ℝ => (s * Real.log r - s * Real.log s) / (π * (1 - s ^ 2) ^ 2))
      (Icc 0 r) := by
    apply ContinuousOn.div _ (by fun_prop) hden
    exact Continuous.continuousOn
      ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
  refine ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs => ?_) measurableSet_Ioo
  rw [bergmanLogProfile, Real.log_div hr0.ne' hs.1.ne']
  ring

theorem integral_bergmanLogProfile {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in Ioo 0 r, bergmanLogProfile r s = π⁻¹ * (-(1 / 4) * Real.log (1 - r ^ 2)) := by
  rw [← integral_diskBergmanKernel hr0 hr1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr0.le, ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [bergmanLogProfile]
  field_simp

/-- **The Bergman-kernel integral of the logarithmic weight.** -/
theorem lintegral_ball_bergmanLog {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ u in ball (0 : ℂ) r, ENNReal.ofReal (Real.log (r / ‖u‖) / (π * (1 - ‖u‖ ^ 2) ^ 2)) =
      ENNReal.ofReal (-(1 / 2) * Real.log (1 - r ^ 2)) := by
  classical
  set h : ℝ → ℝ≥0∞ := (Iio r).indicator
    (fun t => ENNReal.ofReal (Real.log (r / t) / (π * (1 - t ^ 2) ^ 2)))
  have hmeas : Measurable h := by
    refine Measurable.indicator ?_ measurableSet_Iio
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hind : (ball (0 : ℂ) r).indicator
      (fun u => ENNReal.ofReal (Real.log (r / ‖u‖) / (π * (1 - ‖u‖ ^ 2) ^ 2))) =
      fun u => h ‖u‖ := by
    funext u
    simp only [h]
    by_cases hu : ‖u‖ < r
    · rw [indicator_of_mem (mem_ball_zero_iff.mpr hu), indicator_of_mem (mem_Iio.mpr hu)]
    · rw [indicator_of_notMem (fun h' => hu (mem_ball_zero_iff.mp h')),
        indicator_of_notMem (fun h' => hu (mem_Iio.mp h'))]
  rw [← lintegral_indicator measurableSet_ball, hind, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod]
  have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 • h ‖Complex.polarCoord.symm p‖ = ENNReal.ofReal p.1 * h p.1 * 1 := by
    intro p hp
    rw [Complex.norm_polarCoord_symm, abs_of_pos (mem_prod.mp hp).1, smul_eq_mul, mul_one]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    ← Measure.prod_restrict]
  have hpm := lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-π) π)) (f := fun s => ENNReal.ofReal s * h s)
    (g := fun _ : ℝ => (1 : ℝ≥0∞)) (ENNReal.measurable_ofReal.mul hmeas).aemeasurable
    aemeasurable_const
  simp only at hpm
  rw [hpm, setLIntegral_one, Real.volume_Ioo, show π - -π = 2 * π by ring]
  have hrad : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * h s =
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (bergmanLogProfile r s) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext s
    simp only [h, Set.indicator_apply, mem_Ioi, mem_Ioo, mem_Iio]
    by_cases hs0 : 0 < s
    · by_cases hsr : s < r
      · rw [if_pos hs0, if_pos hsr, if_pos ⟨hs0, hsr⟩, ← ENNReal.ofReal_mul hs0.le,
          bergmanLogProfile, mul_div_assoc]
      · simp [hs0, hsr]
    · simp [hs0]
  rw [hrad, ← ofReal_integral_eq_lintegral_ofReal (bergmanLogProfile_integrableOn hr0 hr1),
    integral_bergmanLogProfile hr0 hr1, ← ENNReal.ofReal_mul]
  · congr 1
    field_simp
    ring
  · have : Real.log (1 - r ^ 2) ≤ 0 := Real.log_nonpos (by nlinarith) (by nlinarith)
    have : 0 ≤ π⁻¹ := inv_nonneg.mpr pi_pos.le
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1 : 0 ≤ Real.log (r / s) := Real.log_nonneg ((one_le_div hs.1).mpr hs.2.le)
    unfold bergmanLogProfile
    exact div_nonneg (mul_nonneg hs.1.le h1) (by positivity)

end ArithCoh.FaltingsTalk
