module

public import RequestProject.Archimedean.WentworthCircleFourierTests

set_option autoImplicit false

/-!
# Weak angular differentiation defined by genuine periodic tests

The definition is integration by parts in the actual normalized circle L²
pairing. The signed Fourier law is proved from this definition, not assumed.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open scoped ComplexConjugate
attribute [-simp] coeff_eq_integral

/-- Weak angular derivative, tested against every actual C¹ periodic complex
function. Haar normalization is dθ/(2π); the first argument is conjugated. -/
def WeakAngularDerivative (f g : H) : Prop :=
  ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ)
    (hp : Function.Periodic φ (2 * Real.pi)),
    inner ℂ (traceC φ hφ.continuous hp) g =
      -inner ℂ (derivativeTraceC φ hφ hp) f

/-- The genuine Hilbert coefficient is its pairing with the actual circle mode. -/
theorem coeff_eq_inner (f : H) (n : ℤ) : coeff f n = inner ℂ (mode n) f := by
  simp only [coeff, transform, mode, HilbertBasis.repr_apply_apply]

private theorem signed_inner (n : ℤ) (a b : ℂ) :
    inner ℂ a ((Complex.I * (n : ℂ)) * b) =
      -inner ℂ ((Complex.I * (n : ℂ)) * a) b := by
  simp only [RCLike.inner_apply, map_mul, map_intCast, Complex.conj_I]
  ring

/-- Testing the genuine weak identity against actual monomials produces the
signed derivative coefficient equation, including the constant mode. -/
theorem WeakAngularDerivative.coeff {f g : H} (h : WeakAngularDerivative f g) (n : ℤ) :
    coeff g n = (Complex.I * (n : ℂ)) * coeff f n := by
  have hh := h (fourierTest n) (fourierTest_contDiff n) (fourierTest_periodic n)
  rw [traceC_fourierTest, derivativeTraceC_fourierTest, inner_smul_left] at hh
  simpa only [← coeff_eq_inner, map_mul, map_intCast, Complex.conj_I, neg_mul, neg_neg] using hh

/-- Parseval upgrades the coefficient identity to the full genuine weak test
identity for every C¹ periodic test, without imposing a zero-average input. -/
theorem weakAngularDerivative_of_coeff {f g : H}
    (h : ∀ n : ℤ, coeff g n = (Complex.I * (n : ℂ)) * coeff f n) :
    WeakAngularDerivative f g := by
  intro φ hφ hp
  have hs := lp.hasSum_inner (𝕜 := ℂ) (transform (traceC φ hφ.continuous hp)) (transform g)
  have ht := (lp.hasSum_inner (𝕜 := ℂ) (transform (derivativeTraceC φ hφ hp)) (transform f)).neg
  rw [transform.inner_map_map] at hs ht
  apply hs.unique
  convert ht using 1
  funext n
  change inner ℂ (coeff (traceC φ hφ.continuous hp) n) (coeff g n) =
    -inner ℂ (coeff (derivativeTraceC φ hφ hp) n) (coeff f n)
  rw [h n, coeff_derivativeTraceC]
  exact signed_inner n _ _

theorem weakAngularDerivative_iff_coeff (f g : H) :
    WeakAngularDerivative f g ↔
      ∀ n : ℤ, coeff g n = (Complex.I * (n : ℂ)) * coeff f n :=
  ⟨fun h => h.coeff, weakAngularDerivative_of_coeff⟩

/-- The actual weak derivative is unique as an L² equivalence class. -/
theorem WeakAngularDerivative.unique {f g h : H}
    (hg : WeakAngularDerivative f g) (hh : WeakAngularDerivative f h) : g = h := by
  apply coeff_ext
  intro n
  rw [hg.coeff n, hh.coeff n]

/-- The weak derivative has zero mean even when its input has a nonzero constant mode. -/
theorem WeakAngularDerivative.mean_zero {f g : H} (h : WeakAngularDerivative f g) :
    WentworthCircle.coeff g 0 = 0 := by
  rw [h.coeff]
  simp only [Int.cast_zero, mul_zero, zero_mul]

end ArithCoh.Archimedean.WentworthCircle
end
