module

public import RequestProject.Archimedean.WentworthCollarRadialTrace

set_option autoImplicit false

/-!
# Actual exterior-oriented normal trace and Green positivity on a finite collar

The normal at the inner circle points towards decreasing radius. Its trace
is formed from the actual radial derivative, then placed in the same complex
circle L² space as Wentworth's Fourier operator. With zero outer flux, the
Green pairing is exactly the nonnegative bulk energy. Zero outer flux is an
explicit boundary condition; no compact exterior surface or solution operator
is being asserted.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle MeasureTheory Set

/-- The actual outward normal derivative at the inner boundary of an annulus. -/
def innerNormal (u : Plane → ℝ) (ε θ : ℝ) : ℝ :=
  -deriv (fun r : ℝ => u (Real.log r, θ)) ε

theorem innerNormal_eq {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (ε : ℝ) (hε : ε ≠ 0) (θ : ℝ) :
    innerNormal u ε θ = -ε⁻¹ * dx u (Real.log ε, θ) := by
  rw [innerNormal, (hasDerivAt_radial hu ε hε θ).deriv, neg_mul]

theorem innerNormal_continuous {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (ε : ℝ) (hε : ε ≠ 0) : Continuous (innerNormal u ε) := by
  have heq : innerNormal u ε = fun θ => -ε⁻¹ * dx u (Real.log ε, θ) :=
    funext (innerNormal_eq (hu.differentiable (by norm_num)) ε hε)
  rw [heq]
  exact continuous_const.mul
    ((contDiff_dx hu).continuous.comp (continuous_const.prodMk continuous_id))

theorem innerNormal_periodic {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : ε ≠ 0) : Function.Periodic (innerNormal u ε) (2 * Real.pi) := by
  intro θ
  rw [innerNormal_eq (hu.differentiable (by norm_num)) ε hε,
    innerNormal_eq (hu.differentiable (by norm_num)) ε hε]
  have hdx : dx u (Real.log ε, θ + 2 * Real.pi) = dx u (Real.log ε, θ) :=
    dx_periodic (hu.differentiable (by norm_num)) (2 * Real.pi) hper (Real.log ε) θ
  rw [hdx]

/-- L² class of the actual exterior-oriented geometric normal derivative. -/
def innerNormalTrace (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : ε ≠ 0) : H :=
  periodicTrace (innerNormal u ε) (innerNormal_continuous hu ε hε)
    (innerNormal_periodic hu hper ε hε)

/-- The radius and Haar normalization cancel to give the geometric flux,
with the exterior sign. This is derived from actual radial differentiation. -/
theorem innerNormalTrace_pairing (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : ε ≠ 0) :
    (2 * Real.pi * ε) *
        (inner ℂ (boundaryTrace u hu hper (Real.log ε))
          (innerNormalTrace u hu hper ε hε)).re =
      -normalFlux u (2 * Real.pi) (Real.log ε) := by
  have hi := periodicTrace_inner (fun θ => u (Real.log ε, θ)) (innerNormal u ε)
    (hu.continuous.comp (continuous_const.prodMk continuous_id))
    (innerNormal_continuous hu ε hε) (hper (Real.log ε))
    (innerNormal_periodic hu hper ε hε)
  change inner ℂ (boundaryTrace u hu hper (Real.log ε))
    (innerNormalTrace u hu hper ε hε) = _ at hi
  rw [hi, Complex.ofReal_re]
  have heq : (fun θ => u (Real.log ε, θ) * innerNormal u ε θ) =
      fun θ => -ε⁻¹ * fluxX u (Real.log ε, θ) := by
    funext θ
    rw [innerNormal_eq (hu.differentiable (by norm_num)) ε hε]
    unfold fluxX
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  change (2 * Real.pi * ε) * ((2 * Real.pi)⁻¹ *
    (-ε⁻¹ * normalFlux u (2 * Real.pi) (Real.log ε))) = _
  field_simp [hε, Real.pi_ne_zero]
  <;> ring

/-- On a finite harmonic collar with zero outer flux, the actual exterior
normal pairing is exactly the positive bulk Dirichlet energy. -/
theorem innerNormalTrace_energy (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : 0 < ε) (b : ℝ) (hab : Real.log ε ≤ b)
    (hharm : ∀ p ∈ Icc (Real.log ε, 0) (b, 2 * Real.pi), laplace u p = 0)
    (hout : normalFlux u (2 * Real.pi) b = 0) :
    (2 * Real.pi * ε) *
        (inner ℂ (boundaryTrace u hu hper (Real.log ε))
          (innerNormalTrace u hu hper ε (ne_of_gt hε))).re =
      ∫ p in Icc (Real.log ε, 0) (b, 2 * Real.pi), energy u p := by
  rw [innerNormalTrace_pairing]
  have h := harmonic_collar_energy hu (2 * Real.pi) (by positivity)
    hper (Real.log ε) b hab hharm
  simpa only [hout, zero_sub] using h

/-- Positivity for the genuine boundary values and normal derivatives of the
finite-collar solution, derived from Green's identity and nonnegative energy. -/
theorem innerNormalTrace_nonneg (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : 0 < ε) (b : ℝ) (hab : Real.log ε ≤ b)
    (hharm : ∀ p ∈ Icc (Real.log ε, 0) (b, 2 * Real.pi), laplace u p = 0)
    (hout : normalFlux u (2 * Real.pi) b = 0) :
    0 ≤ (inner ℂ (boundaryTrace u hu hper (Real.log ε))
      (innerNormalTrace u hu hper ε (ne_of_gt hε))).re := by
  have he := innerNormalTrace_energy u hu hper ε hε b hab hharm hout
  have hn : 0 ≤ ∫ p in Icc (Real.log ε, 0) (b, 2 * Real.pi), energy u p :=
    setIntegral_nonneg measurableSet_Icc fun p _ => energy_nonneg u p
  have hp : 0 < 2 * Real.pi * ε := by positivity
  nlinarith

end ArithCoh.Archimedean.WentworthCollar

end
