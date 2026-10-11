module

public import RequestProject.Archimedean.WentworthLogPolarAngularEnergy
public import RequestProject.Archimedean.WentworthCircleTraceLinear

set_option autoImplicit false

/-!
# The actual Haar-L² norm of a radial circle-trace difference

The previous angular integral inequality is now attached to genuine
quotient-circle L² classes. The norm is the existing probability-Haar norm
dθ/(2π); the 1/(2π) factor is derived from periodicTrace_inner, rather
than being inserted as an unspecified trace normalization.

This treats original smooth fields, not yet the trace of an arbitrary
element of the completed global Dolbeault graph.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

/-- Subtraction in the original real periodic-function trace agrees with
subtraction in the genuine complex Haar-L² circle space. -/
theorem periodicTrace_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f (2 * Real.pi))
    (hq : Function.Periodic g (2 * Real.pi)) :
    periodicTrace (f - g) (hf.sub hg) (hp.sub hq) =
      periodicTrace f hf hp - periodicTrace g hg hq := by
  unfold periodicTrace
  rw [← map_sub]
  congr 1
  ext θ
  simp [periodicTraceMap, AddCircle.liftIoc]

end ArithCoh.Archimedean.WentworthCircle

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle MeasureTheory

/-- Exact norm-squared identity for the difference of two actual real
smooth collar traces in H=L²(dθ/(2π);ℂ). The full period is retained;
there is no zero-mean or harmonicity hypothesis. -/
theorem boundaryTrace_sub_norm_sq (u : Plane → ℝ)
    (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b : ℝ) :
    ‖boundaryTrace u hu hper b - boundaryTrace u hu hper a‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (u (b, θ) - u (a, θ)) ^ 2 := by
  let f : ℝ → ℝ := fun θ => u (b, θ) - u (a, θ)
  have hb : Continuous (fun θ : ℝ => u (b, θ)) :=
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  have ha : Continuous (fun θ : ℝ => u (a, θ)) :=
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous f := hb.sub ha
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro θ
    change u (b, θ + 2 * Real.pi) - u (a, θ + 2 * Real.pi) =
      u (b, θ) - u (a, θ)
    rw [hper b θ, hper a θ]
  have heq : boundaryTrace u hu hper b - boundaryTrace u hu hper a =
      periodicTrace f hf hp := by
    change periodicTrace (fun θ => u (b, θ)) _ _ -
      periodicTrace (fun θ => u (a, θ)) _ _ = _
    simpa only [f] using
      (periodicTrace_sub (fun θ => u (b, θ)) (fun θ => u (a, θ))
        hb ha (hper b) (hper a)).symm
  have hi := periodicTrace_inner f f hf hf hp hp
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (periodicTrace f hf hp)
  rw [RCLike.re_eq_complex_re, hi, Complex.ofReal_re] at hn
  have hsq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * f θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (u (b, θ) - u (a, θ)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [f]
    ring
  calc
    ‖boundaryTrace u hu hper b - boundaryTrace u hu hper a‖ ^ 2 =
      ‖periodicTrace f hf hp‖ ^ 2 := by rw [heq]
    _ = (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * f θ := hn
    _ = _ := by rw [hsq]

/-- Full smooth geometric L² trace-difference estimate, with the exact
normalization of Wentworth's complex circle Hilbert space and the actual
log-polar bulk energy. No supplied DtN operator or trace class appears. -/
theorem roundDiskTrace_sub_norm_sq_le_logBulkEnergy
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a < b) :
    ‖roundDiskTrace u hu b - roundDiskTrace u hu a‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          energy (logPullback u) (t, θ))) := by
  change ‖boundaryTrace (logPullback u) (contDiff_logPullback hu)
      (logPullback_periodic u) b -
      boundaryTrace (logPullback u) (contDiff_logPullback hu)
      (logPullback_periodic u) a‖ ^ 2 ≤ _
  rw [boundaryTrace_sub_norm_sq]
  exact mul_le_mul_of_nonneg_left
    (logPullback_angular_difference_sq_le_bulk_energy hu a b hab)
    (by positivity)

/-- When the genuine inner smooth trace vanishes, only the original
outer trace remains, and its squared Haar norm obeys the same bound. -/
theorem roundDiskTrace_zero_anchor_norm_sq_le_logBulkEnergy
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a < b) (hzero : roundDiskTrace u hu a = 0) :
    ‖roundDiskTrace u hu b‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          energy (logPullback u) (t, θ))) := by
  simpa only [hzero, sub_zero] using
    roundDiskTrace_sub_norm_sq_le_logBulkEnergy u hu a b hab

end ArithCoh.Archimedean.WentworthCollar
end
