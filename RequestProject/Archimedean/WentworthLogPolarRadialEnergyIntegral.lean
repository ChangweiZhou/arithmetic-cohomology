module

public import RequestProject.Archimedean.WentworthLogPolarRadialCauchy

set_option autoImplicit false

/-!
# Actual Cartesian-energy bound for smooth logarithmic-radius traces

This combines the derived radial fundamental theorem, a proved interval
Cauchy--Schwarz inequality, and the exact conformal energy identity.
The right side contains the actual Euclidean Cartesian gradient of the
original field with its proved Jacobian exp(2t), not a supplied positive
operator or formal boundary norm.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- A smooth real Cartesian field has a continuous energy density. -/
theorem continuous_energy {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (energy u) := by
  unfold energy
  exact ((contDiff_dx hu).continuous.pow 2).add
    ((contDiff_dy hu).continuous.pow 2)

/-- Along any actual ray, the squared radial derivative is integrally
controlled by the conformally weighted Cartesian gradient energy. -/
theorem logPullback_radial_derivative_integral_le_cartesian_energy
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b θ : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, dx (logPullback u) (t, θ) ^ 2) ≤
      ∫ t in a..b, Real.exp (2 * t) * energy u (logPolar (t, θ)) := by
  have hD : Continuous (fun t : ℝ => dx (logPullback u) (t, θ) ^ 2) :=
    (((contDiff_dx (contDiff_logPullback hu)).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2)
  have hp : Continuous (fun t : ℝ => logPolar (t, θ)) :=
    (contDiff_logPolar 1).continuous.comp (continuous_id.prodMk continuous_const)
  have hE : Continuous (fun t : ℝ =>
      Real.exp (2 * t) * energy u (logPolar (t, θ))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_energy hu).comp hp)
  apply intervalIntegral.integral_mono_on hab
    (hD.intervalIntegrable a b) (hE.intervalIntegrable a b)
  intro t _
  exact logPullback_radial_deriv_sq_le_energy
    (hu.differentiable (by norm_num)) (t, θ)

/-- The actual smooth boundary-value difference is controlled by the
Cartesian energy along the genuine radial ray, including the Jacobian.
This is the sharp pointwise precursor of Wentworth's L² collar estimate. -/
theorem logPullback_radial_difference_sq_le_cartesian_energy
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b θ : ℝ) (hab : a < b) :
    (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2 ≤
      (b - a) * (∫ t in a..b,
        Real.exp (2 * t) * energy u (logPolar (t, θ))) := by
  calc
    _ ≤ (b - a) * (∫ t in a..b,
        dx (logPullback u) (t, θ) ^ 2) :=
      logPullback_radial_difference_sq_le_integral hu a b θ hab
    _ ≤ (b - a) * (∫ t in a..b,
        Real.exp (2 * t) * energy u (logPolar (t, θ))) :=
      mul_le_mul_of_nonneg_left
        (logPullback_radial_derivative_integral_le_cartesian_energy
          hu a b θ hab.le) (sub_nonneg.mpr hab.le)

end ArithCoh.Archimedean.WentworthCollar
end
