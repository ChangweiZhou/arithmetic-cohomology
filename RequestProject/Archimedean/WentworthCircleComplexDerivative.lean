module

public import RequestProject.Archimedean.WentworthCircleComplexTrace
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false

/-!
# Actual angular differentiation of smooth periodic circle traces

The derivative is the real derivative of the original function. Its Fourier
coefficient law is obtained from integration by parts, including cancellation
of the periodic seam. No spectral derivative equation is assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory

/-- Differentiation commutes with an actual period, even for the total derivative. -/
theorem periodic_derivC {f : ℝ → ℂ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have heq : (fun y => f (y + T)) = f := funext hper
  exact (deriv_comp_add_const f T x).symm.trans
    (congrArg (fun g : ℝ → ℂ => deriv g x) heq)

/-- The angular derivative's genuine L² class. -/
def derivativeTraceC (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) : H :=
  traceC (deriv f) hf.continuous_deriv_one (periodic_derivC hper)

/-- The signed Fourier derivative law on every nonzero frequency, proved by
actual one-dimensional integration by parts with the periodic boundary seam. -/
theorem coeff_derivativeTraceC_nonzero (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) (hn : n ≠ 0) :
    coeff (derivativeTraceC f hf hper) n =
      (Complex.I * (n : ℂ)) * coeff (traceC f hf.continuous hper) n := by
  have hd (x : ℝ) : HasDerivAt f (deriv f x) x :=
    ((hf.differentiable (by norm_num)) x).hasDerivAt
  have hi := fourierCoeffOn_of_hasDerivAt
    (show 0 < 2 * Real.pi by positivity) hn (fun x _ => hd x)
    (hf.continuous_deriv_one.intervalIntegrable 0 (2 * Real.pi))
  have hend : (f (2 * Real.pi) : ℂ) = (f 0 : ℂ) := by
    simpa only [zero_add] using (hper 0)
  simp only [hend, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hi
  rw [derivativeTraceC, coeff_traceC_eqOn, coeff_traceC_eqOn]
  let A := fourierCoeffOn (show 0 < 2 * Real.pi by positivity) f n
  let B := fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (deriv f) n
  change B = (Complex.I * (n : ℂ)) * A
  have hh : A = 1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
      (-((2 * Real.pi : ℝ) : ℂ) * B) := by
    simpa only [neg_mul] using hi
  rw [hh]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  push_cast
  field_simp [hp, hn', Complex.I_ne_zero]
  <;> ring

/-- Periodicity forces the actual derivative's zero coefficient to vanish. -/
theorem coeff_derivativeTraceC_zero (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) : coeff (derivativeTraceC f hf hp) 0 = 0 := by
  rw [derivativeTraceC, coeff_traceC_eqOn, fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hf.differentiable (by norm_num)) x)
    (hf.continuous_deriv_one.intervalIntegrable 0 (2 * Real.pi))]
  have he : f (2 * Real.pi) = f 0 := by simpa only [zero_add] using hp 0
  rw [he, sub_self, smul_zero]

/-- The actual derivative law includes both signs and the zero mode. -/
theorem coeff_derivativeTraceC (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    coeff (derivativeTraceC f hf hp) n =
      (Complex.I * (n : ℂ)) * coeff (traceC f hf.continuous hp) n := by
  by_cases hn : n = 0
  · subst n
    simp only [coeff_derivativeTraceC_zero, Int.cast_zero, mul_zero, zero_mul]
  · exact coeff_derivativeTraceC_nonzero f hf hp n hn

end ArithCoh.Archimedean.WentworthCircle

end
