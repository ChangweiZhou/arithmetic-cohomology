module

public import RequestProject.Archimedean.WentworthCircleWeakDerivative

set_option autoImplicit false

/-! Literal integral interpretation of the weak test equation for arbitrary
L² input and derivative classes, with the genuine probability Haar measure. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open MeasureTheory
open scoped ComplexConjugate

/-- Only the test is continuous: the other argument is an arbitrary genuine L² class. -/
theorem traceC_inner_L2 (φ : ℝ → ℂ) (hφ : Continuous φ)
    (hp : Function.Periodic φ (2 * Real.pi)) (g : H) :
    inner ℂ (traceC φ hφ hp) g =
      ∫ θ : Angle, g θ * conj (traceMapC φ hφ hp θ) ∂AddCircle.haarAddCircle := by
  unfold traceC
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(traceMapC φ hφ hp).coeFn_toLp (p := 2) (𝕜 := ℂ)
    AddCircle.haarAddCircle] with θ hθ
  rw [RCLike.inner_apply, hθ]

/-- The weak relation is exactly the actual integral integration-by-parts
identity, without pointwise regularity assumptions on either L² class. -/
theorem weakAngularDerivative_iff_integral (f g : H) :
    WeakAngularDerivative f g ↔
      ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ)
        (hp : Function.Periodic φ (2 * Real.pi)),
        (∫ θ : Angle, g θ * conj (traceMapC φ hφ.continuous hp θ)
          ∂AddCircle.haarAddCircle) =
        -(∫ θ : Angle, f θ * conj (traceMapC (deriv φ) hφ.continuous_deriv_one
          (periodic_derivC hp) θ) ∂AddCircle.haarAddCircle) := by
  unfold WeakAngularDerivative derivativeTraceC
  simp only [traceC_inner_L2]

end ArithCoh.Archimedean.WentworthCircle
end
