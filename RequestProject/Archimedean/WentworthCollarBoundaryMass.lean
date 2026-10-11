module

public import RequestProject.Archimedean.WentworthCollarGreen

set_option autoImplicit false

/-!
# Boundary mass from actual divergence, along a finite harmonic collar

This is the first half of the calculation in Wentworth Lemma 3.3: the
change of angular L² mass is twice the integral of the longitudinal flux.
No differentiability of a supplied abstract Hilbert-valued curve is assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- Unnormalized angular squared boundary mass. -/
def boundaryMass (u : Plane → ℝ) (T t : ℝ) : ℝ :=
  ∫ θ in 0..T, u (t, θ) * u (t, θ)

/-- Divergence of `(u²,0)` gives the exact change of actual angular mass. -/
theorem boundaryMass_sub {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T a b : ℝ) :
    boundaryMass u T b - boundaryMass u T a =
      2 * ∫ t in a..b, normalFlux u T t := by
  let F : Plane → Plane →L[ℝ] ℝ := fun p =>
    u p • fderiv ℝ u p + u p • fderiv ℝ u p
  have heq : (fun p : Plane => F p (1, 0) + (0 : Plane →L[ℝ] ℝ) (0, 1)) =
      fun p => 2 * fluxX u p := by
    funext p
    simp only [F, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul, add_zero]
    change u p * dx u p + u p * dx u p = 2 * (u p * dx u p)
    ring
  have hi : IntegrableOn (fun p : Plane => F p (1, 0) +
      (0 : Plane →L[ℝ] ℝ) (0, 1)) (uIcc a b ×ˢ uIcc 0 T) := by
    rw [heq]
    exact (continuous_const.mul (contDiff_fluxX hu).continuous).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)
  have h := integral2_divergence_prod_of_hasFDerivAt
    (fun p : Plane => u p * u p) (fun _ : Plane => (0 : ℝ)) F
    (fun _ : Plane => (0 : Plane →L[ℝ] ℝ)) a 0 b T
    (hu.continuous.mul hu.continuous).continuousOn continuousOn_const
    (fun p _ => ((hu.differentiable (by norm_num)) p).hasFDerivAt.mul
      ((hu.differentiable (by norm_num)) p).hasFDerivAt)
    (fun p _ => hasFDerivAt_const (0 : ℝ) p) hi
  have hv (t θ : ℝ) : F (t, θ) (1, 0) + (0 : Plane →L[ℝ] ℝ) (0, 1) =
      2 * fluxX u (t, θ) := congrFun heq (t, θ)
  simp_rw [hv] at h
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_zero,
    sub_self, zero_add] at h
  exact h.symm

/-- With nonpositive outer flux, actual harmonicity forces all inward fluxes
nonpositive, so the angular mass cannot grow towards the outer end. -/
theorem boundaryMass_antitone {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T : ℝ) (hT : 0 ≤ T)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, T), laplace u p = 0)
    (hout : normalFlux u T b ≤ 0) :
    boundaryMass u T b ≤ boundaryMass u T a := by
  have hf : ∀ t ∈ Icc a b, normalFlux u T t ≤ 0 := by
    intro t ht
    apply le_trans (harmonic_collar_flux_mono hu T hT hper t b ht.2 ?_) hout
    intro p hp
    apply hharm p
    exact ⟨⟨ht.1.trans hp.1.1, hp.1.2⟩, hp.2⟩
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab
    (fun t ht => neg_nonneg.mpr (hf t ht))
  rw [intervalIntegral.integral_neg] at hn
  have hm := boundaryMass_sub hu T a b
  linarith

end ArithCoh.Archimedean.WentworthCollar

end
