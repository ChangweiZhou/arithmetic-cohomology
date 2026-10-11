module

public import RequestProject.Archimedean.WentworthCollarMean
public import RequestProject.Archimedean.WentworthDiskNormalZeroMode

set_option autoImplicit false

/-! The literal constant Fourier mode is preserved on a harmonic annulus
when the actual disk Laplacian bulk is zero. All boundary classes are genuine
circle traces in probability Haar measure. -/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory Set

theorem boundaryTrace_coeff_zero (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi)) (t : ℝ) :
    coeff (boundaryTrace u hu hper t) 0 =
      (((2 * Real.pi)⁻¹ * angularMean u (2 * Real.pi) t : ℝ) : ℂ) := by
  have hone : boundaryTrace (fun _ : Plane => (1 : ℝ)) contDiff_const
      (fun _ _ => rfl) t = mode 0 := by
    simpa only [roundDiskTrace, logPullback, Function.comp_apply] using roundDiskTrace_one_eq_mode_zero t
  have hi := periodicTrace_inner (fun _ : ℝ => (1 : ℝ)) (fun θ => u (t, θ))
    continuous_const (hu.continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ => rfl) (hper t)
  change inner ℂ (boundaryTrace (fun _ : Plane => (1 : ℝ)) contDiff_const
    (fun _ _ => rfl) t) (boundaryTrace u hu hper t) = _ at hi
  rw [hone] at hi
  simpa only [coeff, transform, mode, HilbertBasis.repr_apply_apply, one_mul, angularMean] using hi

/-- Actual constant mode conservation; the zero disk bulk is an explicit
geometric input, later discharged by the original global constant-one test. -/
theorem roundDiskTrace_coeff_zero_eq_of_harmonic_annulus
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace (logPullback u) p = 0)
    (hbulk : (∫ p in roundDisk b, laplace u p) = 0) :
    coeff (roundDiskTrace u hu b) 0 = coeff (roundDiskTrace u hu a) 0 := by
  have hdiv : angularSlope (logPullback u) (2 * Real.pi) b =
      ∫ p in roundDisk b, laplace u p := by
    have h := roundDisk_bilinear_green (u := fun _ : Plane => (1 : ℝ)) contDiff_const hu b
    simpa [mixedEnergy, dx, dy, mixedNormalFlux, mixedFluxX, logPullback,
      angularSlope] using h.symm
  have hm := angularMean_eq_of_harmonic_of_outer_slope_zero
    (contDiff_logPullback hu) (2 * Real.pi) (by positivity) (logPullback_periodic u)
    a b hab hharm (hdiv.trans hbulk)
  rw [roundDiskTrace, roundDiskTrace, boundaryTrace_coeff_zero, boundaryTrace_coeff_zero, hm]

end ArithCoh.Archimedean.WentworthCollar
end
