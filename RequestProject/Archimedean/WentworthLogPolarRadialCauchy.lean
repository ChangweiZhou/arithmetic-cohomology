module

public import RequestProject.Archimedean.WentworthLogPolarRadialFTC

set_option autoImplicit false

/-!
# Radial Cauchy--Schwarz for the actual smooth collar field

The one-dimensional integral square estimate is proved directly by
integrating a nonnegative variance. It is then combined with the genuine
logarithmic-radial fundamental theorem of calculus already obtained.
No pre-assumed Hilbert-valued trace map or harmonic continuation occurs.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- For a real continuous function on a finite interval, the square of
its integral is bounded by interval length times the integral of its square.
This is proved by expanding the nonnegative centered second moment. -/
theorem interval_integral_sq_le_length_mul_integral_sq
    (v : ℝ → ℝ) (hv : Continuous v) (a b : ℝ) (hab : a < b) :
    (∫ t in a..b, v t) ^ 2 ≤
      (b - a) * (∫ t in a..b, v t ^ 2) := by
  let I : ℝ := ∫ t in a..b, v t
  let J : ℝ := ∫ t in a..b, v t ^ 2
  let m : ℝ := I / (b - a)
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hv2 : IntervalIntegrable (fun t => v t ^ 2) volume a b :=
    (hv.pow 2).intervalIntegrable a b
  have hvscale : IntervalIntegrable (fun t => (2 * m) * v t) volume a b :=
    (continuous_const.mul hv).intervalIntegrable a b
  have hnonneg : 0 ≤ ∫ t in a..b, (v t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hexpand :
      (fun t : ℝ => (v t - m) ^ 2) =
        fun t => v t ^ 2 - (2 * m) * v t + m ^ 2 := by
    funext t
    ring
  rw [hexpand] at hnonneg
  rw [intervalIntegral.integral_add (hv2.sub hvscale) intervalIntegrable_const,
    intervalIntegral.integral_sub hv2 hvscale,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  simp only [smul_eq_mul] at hnonneg
  change 0 ≤ J - (2 * m) * I + (b - a) * m ^ 2 at hnonneg
  have hm : (b - a) * m = I := by
    dsimp [m]
    field_simp [hpos.ne']
  have hterm : (2 * m) * I = 2 * (b - a) * m ^ 2 := by
    rw [← hm]
    ring
  rw [hterm] at hnonneg
  have hineq : (b - a) * m ^ 2 ≤ J := by nlinarith
  calc
    I ^ 2 = (b - a) ^ 2 * m ^ 2 := by rw [← hm]; ring
    _ = (b - a) * ((b - a) * m ^ 2) := by ring
    _ ≤ (b - a) * J := mul_le_mul_of_nonneg_left hineq hpos.le

/-- Actual smooth radial value variation is bounded in squared magnitude
by the radial derivative's squared integral. This is the precise
one-dimensional anchor used in the real L² collar trace inequality. -/
theorem logPullback_radial_difference_sq_le_integral
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b θ : ℝ) (hab : a < b) :
    (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2 ≤
      (b - a) * (∫ t in a..b, (dx (logPullback u) (t, θ)) ^ 2) := by
  have hv : Continuous (fun t : ℝ => dx (logPullback u) (t, θ)) :=
    ((contDiff_dx (contDiff_logPullback hu)).continuous.comp
      (continuous_id.prodMk continuous_const))
  rw [logPullback_radial_fundamental hu a b θ]
  exact interval_integral_sq_le_length_mul_integral_sq _ hv a b hab

/-- With a zero inner boundary value, the same bound applies to the
outer value itself, without choosing an abstract boundary trace. -/
theorem logPullback_radial_zero_anchor_sq_le_integral
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b θ : ℝ) (hab : a < b)
    (hzero : logPullback u (a, θ) = 0) :
    (logPullback u (b, θ)) ^ 2 ≤
      (b - a) * (∫ t in a..b, (dx (logPullback u) (t, θ)) ^ 2) := by
  simpa only [hzero, sub_zero] using
    logPullback_radial_difference_sq_le_integral hu a b θ hab

end ArithCoh.Archimedean.WentworthCollar
end
