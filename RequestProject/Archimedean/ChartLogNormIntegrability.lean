module

public import RequestProject.Archimedean.ChartCauchyKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Local integrability of the literal logarithmic singularity

The function is the ordinary real logarithm of the complex norm, embedded in
complex scalars. Its value at the origin is Lean's totalized logarithm value.
The bound by the norm plus its reciprocal proves actual area integrability
on every finite disk. No weak-derivative or flux assumption is introduced.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Metric
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- The actual logarithmic coefficient, with the totalized value zero at the pole. -/
def chartLogNorm (z : ℂ) : ℂ := (Real.log ‖z‖ : ℂ)

@[simp] theorem chartLogNorm_zero : chartLogNorm 0 = 0 := by
  simp [chartLogNorm]

theorem chartLogNorm_measurable : Measurable chartLogNorm :=
  Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)

/-- A literal integrable majorant; it also holds at the totalized pole. -/
theorem chartLogNorm_norm_le (z : ℂ) :
    ‖chartLogNorm z‖ ≤ ‖z‖ + ‖z⁻¹‖ := by
  rw [chartLogNorm, Complex.norm_real, Real.norm_eq_abs, norm_inv]
  apply abs_le.mpr
  constructor
  · linarith [Real.neg_inv_le_log (norm_nonneg z), norm_nonneg z]
  · linarith [Real.log_le_self (norm_nonneg z), inv_nonneg.mpr (norm_nonneg z)]

/-- Actual two-dimensional local integrability, including disks containing the pole. -/
theorem chartLogNorm_integrableOn_ball (R : ℝ) :
    IntegrableOn chartLogNorm (ball 0 R) volume := by
  have hn : IntegrableOn (fun z : ℂ => ‖z‖) (ball 0 R) volume :=
    (continuous_norm.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) R)).mono_set ball_subset_closedBall
  have hi := (complexInv_integrableOn_ball R).norm
  exact (hn.add hi).mono' chartLogNorm_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall chartLogNorm_norm_le)

theorem chartLogNorm_locallyIntegrable : LocallyIntegrable chartLogNorm volume := by
  intro z
  refine ⟨ball 0 (‖z‖ + 1), isOpen_ball.mem_nhds ?_,
    chartLogNorm_integrableOn_ball (‖z‖ + 1)⟩
  simpa only [mem_ball, dist_zero_right] using lt_add_one ‖z‖

/-- Every continuous compact test can be multiplied by the actual logarithm. -/
theorem chartLogNorm_mul_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    Integrable (fun z => chartLogNorm z * φ z) volume :=
  chartLogNorm_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc

/-- The reciprocal coordinate components remain genuine integrable coefficients. -/
theorem complexInv_re_mul_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    Integrable (fun z : ℂ => ((z⁻¹).re : ℂ) * φ z) volume := by
  have hi : Integrable (fun z : ℂ => z⁻¹ * φ z) volume :=
    complexInv_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc
  refine hi.norm.mono'
    ((Complex.measurable_ofReal.comp (Complex.continuous_re.measurable.comp
      measurable_inv)).mul hφ.measurable).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm (z⁻¹)) (norm_nonneg _)

theorem complexInv_neg_im_mul_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    Integrable (fun z : ℂ => (-((z⁻¹).im : ℂ)) * φ z) volume := by
  have hi : Integrable (fun z : ℂ => z⁻¹ * φ z) volume :=
    complexInv_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc
  refine hi.norm.mono'
    (((Complex.measurable_ofReal.comp (Complex.continuous_im.measurable.comp
      measurable_inv)).neg).mul hφ.measurable).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (z⁻¹)) (norm_nonneg _)

end ArithCoh.Archimedean
