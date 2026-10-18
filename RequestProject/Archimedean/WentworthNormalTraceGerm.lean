module

public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.WentworthGeometricNormalLongitudinal

set_option autoImplicit false

/-!
# Genuine circle normal trace depends only on the original C¹ germ

The value-trace cutoff lemma uses equality of function values on a
circle. For the geometric normal one must compare derivatives, which
requires equality on a neighborhood at each circle point. This file
proves that precise analytic bridge for arbitrary C² Cartesian fields.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle
open scoped Topology

/-- The original longitudinal Haar-L² normal is unchanged when two
smooth logarithmic collar fields have identical germs at every
point of one genuine physical circle. -/
theorem longitudinalTrace_congr_circle_germs
    (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hpu : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (hpv : ∀ t, Function.Periodic (fun θ => v (t, θ)) (2 * Real.pi))
    (t : ℝ)
    (hGerm : ∀ θ : ℝ, u =ᶠ[𝓝 (t, θ)] v) :
    longitudinalTrace u hu hpu t = longitudinalTrace v hv hpv t := by
  change periodicTrace (fun θ => dx u (t, θ)) _ _ =
    periodicTrace (fun θ => dx v (t, θ)) _ _
  apply periodicTrace_congr_values
  intro θ
  unfold dx
  exact congrArg (fun A : Plane →L[ℝ] ℝ => A (1, 0))
    ((hGerm θ).fderiv_eq (𝕜 := ℝ))

/-- Unscaled round-disk normal traces are also identical. The proof
keeps the negative exterior-normal orientation and radius factor. -/
theorem roundDiskNormalTrace_congr_circle_germs
    (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (t : ℝ)
    (hGerm : ∀ θ : ℝ,
      logPullback u =ᶠ[𝓝 (t, θ)] logPullback v) :
    roundDiskNormalTrace u hu t = roundDiskNormalTrace v hv t := by
  have hLong := longitudinalTrace_congr_circle_germs
    (logPullback u) (logPullback v)
    (contDiff_logPullback hu) (contDiff_logPullback hv)
    (logPullback_periodic u) (logPullback_periodic v) t hGerm
  change -(innerNormalTrace (logPullback u) (contDiff_logPullback hu)
      (logPullback_periodic u) (Real.exp t) (Real.exp_ne_zero t)) =
    -(innerNormalTrace (logPullback v) (contDiff_logPullback hv)
      (logPullback_periodic v) (Real.exp t) (Real.exp_ne_zero t))
  rw [innerNormalTrace_eq_neg_inv_longitudinalTrace,
    innerNormalTrace_eq_neg_inv_longitudinalTrace, hLong]

end ArithCoh.Archimedean.WentworthCollar
end
