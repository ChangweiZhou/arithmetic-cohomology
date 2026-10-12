module

public import RequestProject.Archimedean.WentworthLogPolarRadialEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
# The actual radial fundamental theorem for smooth logarithmic collars

No boundary operator, Green identity or harmonicity premise is inserted.
The integrand is the genuine longitudinal derivative of the actual field.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- Slice-wise radial fundamental theorem of calculus in logarithmic
coordinates. Both endpoints and the derivative come from the same
constructed real Cartesian field, with no abstract trace assumption. -/
theorem logPullback_radial_fundamental
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (a b θ : ℝ) :
    logPullback u (b, θ) - logPullback u (a, θ) =
      ∫ t in a..b, dx (logPullback u) (t, θ) := by
  let f : ℝ → ℝ := fun t => logPullback u (t, θ)
  have hlog : Differentiable ℝ (logPullback u) :=
    (contDiff_logPullback hu).differentiable (by norm_num)
  have hs : Differentiable ℝ (fun t : ℝ => (t, θ)) :=
    differentiable_id.prodMk (differentiable_const θ)
  have hdiff : ∀ t ∈ uIcc a b, DifferentiableAt ℝ f t := by
    intro t _
    exact (hlog.comp hs) t
  have hderiv : deriv f = fun t => dx (logPullback u) (t, θ) := by
    funext t
    exact (dx_eq_deriv_slice hlog t θ).symm
  have hcont : ContinuousOn (fun t => dx (logPullback u) (t, θ)) (uIcc a b) :=
    ((contDiff_dx (contDiff_logPullback hu)).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hFTC := intervalIntegral.integral_deriv_eq_sub' f hderiv hdiff hcont
  simpa only [f] using hFTC.symm

/-- If the actual smooth field is zero on the anchoring circle, its
outer value is the integral of its literal radial derivative. -/
theorem logPullback_radial_anchored
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b θ : ℝ) (hzero : logPullback u (a, θ) = 0) :
    logPullback u (b, θ) =
      ∫ t in a..b, dx (logPullback u) (t, θ) := by
  have h := logPullback_radial_fundamental hu a b θ
  simpa only [hzero, sub_zero] using h

end ArithCoh.Archimedean.WentworthCollar
end
