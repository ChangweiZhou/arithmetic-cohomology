import RequestProject.Archimedean.ChartLogNormIntegrability
import Mathlib.MeasureTheory.Function.L2Space

/-! L2 logarithmic pole for the ACTUAL normalized arithmetic-surface Green
potential. Immediate intrinsic-FRR consumer: original same-area/operator Green
uniqueness and pole metric covariance. Only original plane logarithm and its
proved integrable reciprocal are used,no abstract Green or regularity premise. -/
noncomputable section
open MeasureTheory Set Metric
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

/-- Unlike the square of the crude reciprocal bound,this majorant is locally
area-integrable in dimension TWO. It also includes the totalized pole value. -/
theorem actualGreenLogNorm_sq_bound (z : ℂ) :
    ‖chartLogNorm z‖ ^ 2 ≤ ‖z‖ ^ 2 + 4 * ‖z⁻¹‖ := by
  rw [chartLogNorm,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_inv]
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  change Real.log r ^ 2 ≤ r ^ 2 + 4 * r⁻¹
  by_cases h1 : 1 ≤ r
  · have hl : 0 ≤ Real.log r := Real.log_nonneg h1
    have hb : Real.log r ≤ r := Real.log_le_self hr
    have hs := mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hr hl)
    nlinarith [inv_nonneg.mpr hr]
  · have h1' : r ≤ 1 := le_of_not_ge h1
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr h1'
    have hs := Real.log_le_self (Real.sqrt_nonneg r⁻¹)
    rw [Real.log_sqrt (inv_nonneg.mpr hr),Real.log_inv] at hs
    have hb : -Real.log r ≤ 2 * Real.sqrt r⁻¹ := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hb)
      (add_nonneg (neg_nonneg.mpr hl) (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Real.sqrt_nonneg r⁻¹)))
    nlinarith [Real.sq_sqrt (inv_nonneg.mpr hr),sq_nonneg r]

/-- Actual logarithmic pole has integrable square on EVERY finite complex disk. -/
theorem actualGreenLogNorm_sq_integrableOn_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => ‖chartLogNorm z‖ ^ 2) (ball 0 R) volume := by
  have hn : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) (ball 0 R) volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) R)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun z : ℂ => 4 * ‖z⁻¹‖) (ball 0 R) volume :=
    (complexInv_integrableOn_ball R).norm.const_mul 4
  refine (hn.add hi).mono' (chartLogNorm_measurable.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with z
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖chartLogNorm z‖)] using
    actualGreenLogNorm_sq_bound z

/-- Literal logarithmic singularity is genuinely L2;no pole integrability
hypothesis is supplied to the actual Green receiver. -/
theorem actualGreenLogNorm_memLp_two_ball (R : ℝ) :
    MemLp chartLogNorm 2 (volume.restrict (ball 0 R)) :=
  (memLp_two_iff_integrable_sq_norm chartLogNorm_measurable.aestronglyMeasurable).mpr
    (actualGreenLogNorm_sq_integrableOn_ball R)

end ArithCoh.Faltings.RiemannRochConstruction
