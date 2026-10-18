module

public import RequestProject.Archimedean.WentworthCircleTraceLinear
public import Mathlib.Analysis.Calculus.FDeriv.Add

set_option autoImplicit false

/-!
# Genuine longitudinal circle normal is real-linear

The original real collar derivative is evaluated from the actual Fréchet
derivative of a C² Cartesian field. We prove that derivative is linear
before descending it to the existing probability-Haar L² circle trace.
No arbitrary derivative values or Fourier boundary operator are supplied.

This module is the linearity input for the geometric exterior
Dirichlet-to-Neumann relation on the original compact complex fibre.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle

/-- Linearity of the actual first Cartesian partial of original smooth
real fields; the equality comes from the Fréchet derivative sum law. -/
theorem dx_add_smooth (u v : Plane → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (p : Plane) :
    dx (u + v) p = dx u p + dx v p := by
  unfold dx
  rw [fderiv_add
    ((hu.differentiable (by norm_num)) p)
    ((hv.differentiable (by norm_num)) p)]
  exact ContinuousLinearMap.add_apply _ _ _

/-- Real scalar linearity of the actual first Cartesian partial.
This is differentiated on the original REAL field, not over ℂ. -/
theorem dx_real_smul_smooth (r : ℝ) (u : Plane → ℝ)
    (hu : ContDiff ℝ 2 u) (p : Plane) :
    dx (r • u) p = r * dx u p := by
  unfold dx
  rw [fderiv_const_smul ((hu.differentiable (by norm_num)) p) r]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- The actual longitudinal derivative's Haar-L² class is additive.
All derivative and periodicity inputs are constructed from C² fields. -/
theorem longitudinalTrace_add_smooth (u v : Plane → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hperu : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (hperv : ∀ x, Function.Periodic (fun θ => v (x, θ)) (2 * Real.pi))
    (b : ℝ) :
    longitudinalTrace (u + v) (hu.add hv)
       (fun x => (hperu x).add (hperv x)) b =
      longitudinalTrace u hu hperu b +
        longitudinalTrace v hv hperv b := by
  change periodicTrace (fun θ => dx (u + v) (b, θ)) _ _ =
      periodicTrace (fun θ => dx u (b, θ)) _ _ +
        periodicTrace (fun θ => dx v (b, θ)) _ _
  simpa only [dx_add_smooth u v hu hv] using
    (periodicTrace_add
      (fun θ => dx u (b, θ)) (fun θ => dx v (b, θ))
      ((contDiff_dx hu).continuous.comp
        (continuous_const.prodMk continuous_id))
      ((contDiff_dx hv).continuous.comp
        (continuous_const.prodMk continuous_id))
      (dx_periodic (hu.differentiable (by norm_num))
        (2 * Real.pi) hperu b)
      (dx_periodic (hv.differentiable (by norm_num))
        (2 * Real.pi) hperv b))

/-- The genuine longitudinal derivative's Haar-L² class is real-linear;
no complex scalar multiplication of real boundary fields is asserted. -/
theorem longitudinalTrace_real_smul_smooth (r : ℝ)
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (b : ℝ) :
    longitudinalTrace (r • u) (hu.const_smul r)
      (fun x θ => by
        change r * u (x, θ + 2 * Real.pi) =
          r * u (x, θ)
        rw [show u (x, θ + 2 * Real.pi) = u (x, θ) from hper x θ]) b =
      r • longitudinalTrace u hu hper b := by
  change periodicTrace (fun θ => dx (r • u) (b, θ)) _ _ =
      r • periodicTrace (fun θ => dx u (b, θ)) _ _
  simpa only [dx_real_smul_smooth r u hu] using
    (periodicTrace_real_smul r
      (fun θ => dx u (b, θ))
      ((contDiff_dx hu).continuous.comp
        (continuous_const.prodMk continuous_id))
      (dx_periodic (hu.differentiable (by norm_num))
        (2 * Real.pi) hper b))

end ArithCoh.Archimedean.WentworthCollar
end
