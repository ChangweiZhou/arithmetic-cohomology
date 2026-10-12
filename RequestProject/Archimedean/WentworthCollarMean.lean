module

public import RequestProject.Archimedean.WentworthBilinearCollar
public import RequestProject.Archimedean.WentworthCollarBoundaryMass

set_option autoImplicit false

/-! Actual angular mean conservation for a harmonic collar with zero total
normal derivative. This is the local calculation behind Wentworth Lemma 3.4. -/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

def angularMean (u : Plane → ℝ) (T t : ℝ) : ℝ := ∫ θ in 0..T, u (t, θ)
def angularSlope (u : Plane → ℝ) (T t : ℝ) : ℝ := ∫ θ in 0..T, dx u (t, θ)

/-- Rectangle divergence with the original field as its first component. -/
theorem angularMean_sub {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (T a b : ℝ) :
    angularMean u T b - angularMean u T a = ∫ t in a..b, angularSlope u T t := by
  have hi : IntegrableOn (fun p : Plane =>
      fderiv ℝ u p (1, 0) + (0 : Plane →L[ℝ] ℝ) (0, 1))
      (uIcc a b ×ˢ uIcc 0 T) := by
    simpa only [ContinuousLinearMap.zero_apply, add_zero] using
      (contDiff_dx hu).continuous.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)
  have h := integral2_divergence_prod_of_hasFDerivAt u (fun _ : Plane => (0 : ℝ))
    (fderiv ℝ u) (fun _ : Plane => (0 : Plane →L[ℝ] ℝ)) a 0 b T
    hu.continuous.continuousOn continuousOn_const
    (fun p _ => (hu.differentiable (by norm_num) p).hasFDerivAt)
    (fun p _ => hasFDerivAt_const (0 : ℝ) p) hi
  simpa only [ContinuousLinearMap.zero_apply, add_zero, intervalIntegral.integral_zero,
    sub_self, zero_add, angularMean, angularSlope, dx] using h.symm

/-- The actual integrated longitudinal derivative is constant on a harmonic
periodic collar, derived from bilinear Green with constant-one test. -/
theorem angularSlope_eq_of_harmonic {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T : ℝ) (hT : 0 ≤ T) (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, T), laplace u p = 0) :
    angularSlope u T b = angularSlope u T a := by
  have h := periodic_bilinear_green_shift (u := fun _ : Plane => (1 : ℝ)) contDiff_const
    hu T hT (fun _ _ => rfl) hper a b 0 hab
  simp only [zero_add] at h
  have hz : (∫ p in Icc (a, 0) (b, T),
      mixedEnergy (fun _ : Plane => (1 : ℝ)) u p + 1 * laplace u p) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro p hp
    simp [mixedEnergy, dx, dy, hharm p hp]
  rw [hz] at h
  have he : 0 = angularSlope u T b - angularSlope u T a := by
    simpa only [mixedNormalFlux, mixedFluxX, one_mul, angularSlope] using h
  linarith

/-- Zero integrated outer normal gives preservation of the original angular
mean, with no zero-average condition on the boundary value. -/
theorem angularMean_eq_of_harmonic_of_outer_slope_zero {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (T : ℝ) (hT : 0 ≤ T)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, T), laplace u p = 0)
    (houter : angularSlope u T b = 0) :
    angularMean u T b = angularMean u T a := by
  have hs : ∀ t ∈ Icc a b, angularSlope u T t = 0 := by
    intro t ht
    rw [← angularSlope_eq_of_harmonic hu T hT hper t b ht.2 ?_, houter]
    intro p hp
    exact hharm p ⟨⟨ht.1.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have hz : (∫ t in a..b, angularSlope u T t) = 0 := by
    calc
      _ = ∫ t in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hs t (by simpa only [uIcc_of_le hab] using ht)
      _ = 0 := intervalIntegral.integral_zero
  have h := angularMean_sub hu T a b
  rw [hz] at h
  exact sub_eq_zero.mp h

end ArithCoh.Archimedean.WentworthCollar
end
