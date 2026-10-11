module

public import RequestProject.Archimedean.WentworthCirclePeriodicTrace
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
theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  have heq : (fun y => f (y + T)) = f := funext hper
  exact (deriv_comp_add_const f T x).symm.trans
    (congrArg (fun g : ℝ → ℝ => deriv g x) heq)

/-- The angular derivative's genuine L² class. -/
def derivativeTrace (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) : H :=
  periodicTrace (deriv f) hf.continuous_deriv_one (periodic_deriv hper)

/-- The geometric trace coefficients agree with the actual interval coefficients. -/
theorem coeff_periodicTrace_eqOn (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    coeff (periodicTrace f hf hper) n =
      fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (fun θ => (f θ : ℂ)) n := by
  rw [coeff_eq_integral, periodicTrace, fourierCoeff_toLp]
  change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => (f θ : ℂ))) n = _
  simpa only [zero_add] using
    (fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0) (fun θ => (f θ : ℂ)) n)

/-- The signed Fourier derivative law on every nonzero frequency, proved by
actual one-dimensional integration by parts with the periodic boundary seam. -/
theorem coeff_derivativeTrace_nonzero (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) (hn : n ≠ 0) :
    coeff (derivativeTrace f hf hper) n =
      (Complex.I * (n : ℂ)) * coeff (periodicTrace f hf.continuous hper) n := by
  have hd (x : ℝ) : HasDerivAt (fun θ => (f θ : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    ((hf.differentiable (by norm_num)) x).hasDerivAt.ofReal_comp
  have hi := fourierCoeffOn_of_hasDerivAt
    (show 0 < 2 * Real.pi by positivity) hn (fun x _ => hd x)
    ((Complex.continuous_ofReal.comp hf.continuous_deriv_one).intervalIntegrable 0 (2 * Real.pi))
  have hend : (f (2 * Real.pi) : ℂ) = (f 0 : ℂ) := by
    simpa only [zero_add] using congrArg Complex.ofReal (hper 0)
  simp only [hend, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hi
  rw [derivativeTrace, coeff_periodicTrace_eqOn, coeff_periodicTrace_eqOn]
  let A := fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (fun θ => (f θ : ℂ)) n
  let B := fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (fun θ => ((deriv f θ : ℝ) : ℂ)) n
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

end ArithCoh.Archimedean.WentworthCircle

end
