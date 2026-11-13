import FaltingsRRActualGreenLogL2
import Mathlib.MeasureTheory.Group.Integral

/-! L2 translated cutoff pole for the actual original Green construction.
Immediate intrinsic-FRR consumer: actual normalized Green L2,then same-area
operator uniqueness and residue metric covariance. No Green interface input. -/
noncomputable section
open MeasureTheory Set Metric
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

/-- The actual logarithm's square is locally area-integrable. -/
theorem actualGreenLogNorm_sq_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => ‖chartLogNorm z‖ ^ 2) volume := by
  intro z
  refine ⟨ball 0 (‖z‖ + 1),isOpen_ball.mem_nhds ?_,
    actualGreenLogNorm_sq_integrableOn_ball (‖z‖ + 1)⟩
  simpa only [mem_ball,dist_zero_right] using lt_add_one ‖z‖

/-- Translation is actual Lebesgue-measure transport,including the pole. -/
theorem actualGreenLogNormAt_sq_locallyIntegrable (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => ‖chartLogNorm (z-a)‖ ^ 2) volume := by
  have hm : LocallyIntegrable (fun z : ℂ => ‖chartLogNorm z‖ ^ 2)
      (Measure.map (Homeomorph.addRight (-a)) volume) := by
    simpa only [Homeomorph.coe_addRight,map_add_right_eq_self] using
      actualGreenLogNorm_sq_locallyIntegrable
  have ht := (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-a))
    (μ := (volume : Measure ℂ))).mp hm
  simpa only [Function.comp_def,Homeomorph.coe_addRight,sub_eq_add_neg] using ht

/-- Actual compact cutoff times shifted logarithm is L2,with no singularity
integrability premise. The original constructed cutoff supplies these
continuous/compact properties by its genuine test-function data. -/
theorem actualGreenLogNormAt_cutoff_memLp_two (a : ℂ) (φ : ℂ → ℂ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun z => φ z * chartLogNorm (z-a)) 2 volume := by
  have hsq : HasCompactSupport (fun z => ‖φ z‖ ^ 2) := by
    simpa only [pow_two,Pi.mul_apply] using
      (hc.norm.mul_right (f' := fun z => ‖φ z‖))
  have hi : Integrable (fun z => ‖chartLogNorm (z-a)‖ ^ 2 * ‖φ z‖ ^ 2) volume := by
    simpa only [smul_eq_mul] using
      (actualGreenLogNormAt_sq_locallyIntegrable a).integrable_smul_right_of_hasCompactSupport
        (hφ.norm.pow 2) hsq
  refine (memLp_two_iff_integrable_sq_norm
    (hφ.measurable.mul (chartLogNorm_measurable.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable).mpr ?_
  simpa only [norm_mul,mul_pow,mul_comm] using hi

end ArithCoh.Faltings.RiemannRochConstruction
