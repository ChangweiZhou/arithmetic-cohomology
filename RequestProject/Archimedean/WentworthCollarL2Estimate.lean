module

public import RequestProject.Archimedean.WentworthCollarBoundaryMass
public import RequestProject.Archimedean.WentworthCollarRadialTrace

set_option autoImplicit false

/-!
# A finite-collar version of Wentworth's actual L² continuation estimate

The fields are genuine real C² harmonic functions in logarithmic coordinates.
The boundary classes live in the existing normalized complex circle L² space.
The exterior-sign outer flux condition is explicit; attaching the compact
exterior, and proving existence for arbitrary Sobolev data, remain separate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle Set

/-- The actual boundary L² norm has precisely the probability-Haar scaling. -/
theorem boundaryTrace_norm_sq (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi)) (t : ℝ) :
    ‖boundaryTrace u hu hper t‖ ^ 2 =
      (2 * Real.pi)⁻¹ * boundaryMass u (2 * Real.pi) t := by
  have hi := periodicTrace_inner (fun θ => u (t, θ)) (fun θ => u (t, θ))
    (hu.continuous.comp (continuous_const.prodMk continuous_id))
    (hu.continuous.comp (continuous_const.prodMk continuous_id)) (hper t) (hper t)
  change inner ℂ (boundaryTrace u hu hper t) (boundaryTrace u hu hper t) = _ at hi
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (boundaryTrace u hu hper t)
  rw [RCLike.re_eq_complex_re, hi, Complex.ofReal_re] at hn
  exact hn

/-- The actual harmonic continuation cannot decrease the norm towards the
puncture, provided the outer exterior-sign Green flux is nonpositive. -/
theorem boundaryTrace_norm_outer_le_inner (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0)
    (hout : normalFlux u (2 * Real.pi) b ≤ 0) :
    ‖boundaryTrace u hu hper b‖ ≤ ‖boundaryTrace u hu hper a‖ := by
  have hm := boundaryMass_antitone hu (2 * Real.pi) (by positivity) hper a b hab hharm hout
  have hsq : ‖boundaryTrace u hu hper b‖ ^ 2 ≤ ‖boundaryTrace u hu hper a‖ ^ 2 := by
    rw [boundaryTrace_norm_sq, boundaryTrace_norm_sq]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  nlinarith [norm_nonneg (boundaryTrace u hu hper a), norm_nonneg (boundaryTrace u hu hper b)]

end ArithCoh.Archimedean.WentworthCollar

end
