module

public import RequestProject.Archimedean.HeatConstructedZetaContinuation
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The derivative at zero of the actual two-term Mellin construction.
The finite-part heat integral is convergent, and the resulting derivative
is real. No determinant-line, cohomology or Quillen comparison is assumed
or asserted. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

/-- The real function whose complexification is the actual Mellin remainder. -/
def twoTermHeatRemainderReal (eigenvalue : ι → ℝ)
    (E : TwoTermExpansion eigenvalue) (a t : ℝ) : ℝ :=
  spectralTrace eigenvalue t - (Nat.card (ZeroIndex eigenvalue) : ℝ) -
    (Ioc 0 a).indicator
      (fun u : ℝ => E.leading / u + E.constantTerm -
        (Nat.card (ZeroIndex eigenvalue) : ℝ)) t

theorem twoTermHeatRemainderReal_ofReal (E : TwoTermExpansion eigenvalue)
    (a t : ℝ) :
    (twoTermHeatRemainderReal eigenvalue E a t : ℂ) =
      twoTermHeatRemainder eigenvalue E a t := by
  classical
  by_cases ht : t ∈ Ioc 0 a
  · simp [twoTermHeatRemainderReal, twoTermHeatRemainder, positiveHeatFunction, ht]
  · simp [twoTermHeatRemainderReal, twoTermHeatRemainder, positiveHeatFunction, ht]

theorem twoTermHeatRemainder_mellin_zero_integrand
    (E : TwoTermExpansion eigenvalue) (a t : ℝ) :
    (t : ℂ) ^ ((0 : ℂ) - 1) • twoTermHeatRemainder eigenvalue E a t =
      ((twoTermHeatRemainderReal eigenvalue E a t / t : ℝ) : ℂ) := by
  rw [← twoTermHeatRemainderReal_ofReal]
  simp only [zero_sub, Complex.cpow_neg_one, smul_eq_mul,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- This is an actual convergent integral, rather than a totalized divergent integral. -/
theorem SpectralControl.twoTermHeatRemainderReal_integrable_div
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    IntegrableOn (fun t : ℝ => twoTermHeatRemainderReal eigenvalue E a t / t)
      (Ioi 0) := by
  have h := S.twoTermHeatRemainder_mellinConvergent E ha haE
    (s := 0) (by simpa using E.exponent_pos)
  simp only [MellinConvergent, twoTermHeatRemainder_mellin_zero_integrand] at h
  have hr := h.re
  simpa only [Complex.ofReal_re] using hr

def twoTermHeatFinitePartIntegral (eigenvalue : ι → ℝ)
    (E : TwoTermExpansion eigenvalue) (a : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, twoTermHeatRemainderReal eigenvalue E a t / t

theorem twoTermHeatRemainder_mellin_zero_eq
    (E : TwoTermExpansion eigenvalue) (a : ℝ) :
    mellin (twoTermHeatRemainder eigenvalue E a) 0 =
      (twoTermHeatFinitePartIntegral eigenvalue E a : ℂ) := by
  simp only [mellin, twoTermHeatRemainder_mellin_zero_integrand,
    twoTermHeatFinitePartIntegral]
  exact integral_complex_ofReal

/-- The real finite-part formula, including cutoff and Gamma-normalization terms. -/
def twoTermZetaDerivativeValue (eigenvalue : ι → ℝ)
    (E : TwoTermExpansion eigenvalue) (a : ℝ) : ℝ :=
  twoTermHeatFinitePartIntegral eigenvalue E a +
    (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) * Real.log a -
    E.leading / a + Real.eulerMascheroniConstant *
      (E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ))

/-- Differentiation uses the already proved holomorphy of the remainder.
Because it is multiplied by `s`, its derivative does not enter the value at zero. -/
theorem SpectralControl.twoTermMellinZeta_hasDerivAt_zero
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    HasDerivAt (twoTermMellinZeta eigenvalue E a)
      (twoTermZetaDerivativeValue eigenvalue E a : ℂ) 0 := by
  let M : ℂ → ℂ := mellin (twoTermHeatRemainder eigenvalue E a)
  let B : ℂ := ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hid : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id 0
  have hM : DifferentiableAt ℂ M 0 :=
    S.twoTermHeatRemainder_mellin_differentiableAt E ha haE
      (by simpa using E.exponent_pos)
  have hp : HasDerivAt (fun s : ℂ => (a : ℂ) ^ s)
      (Complex.log (a : ℂ)) 0 := by
    simpa using hid.const_cpow (c := (a : ℂ)) (Or.inl ha0)
  have hq : DifferentiableAt ℂ
      (fun s : ℂ => M s + (E.leading : ℂ) * (a : ℂ) ^ (s - 1) / (s - 1)) 0 := by
    apply hM.add
    exact (((differentiableAt_id.sub_const 1).const_cpow
      (Or.inl ha0)).const_mul (E.leading : ℂ)).div
      (differentiableAt_id.sub_const 1) (by norm_num)
  have hn : HasDerivAt
      (fun s : ℂ => s * (M s + (E.leading : ℂ) * (a : ℂ) ^ (s - 1) / (s - 1)) +
        (a : ℂ) ^ s * B)
      (M 0 - (E.leading : ℂ) / (a : ℂ) + Complex.log (a : ℂ) * B) 0 := by
    apply ((hid.mul hq.hasDerivAt).add (hp.mul_const B)).congr_deriv
    simp only [one_mul, zero_mul, add_zero, zero_sub, Complex.cpow_neg_one,
      div_neg, div_one, div_eq_mul_inv]
    ring
  have hGamma : HasDerivAt (fun s : ℂ => Complex.Gamma (s + 1))
      (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    simpa only [Function.comp_def, mul_one] using
      Complex.hasDerivAt_Gamma_one.comp_of_eq 0 (hid.add_const 1) (by simp)
  have hGammaInv : HasDerivAt (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹)
      (Real.eulerMascheroniConstant : ℂ) 0 := by
    simpa using hGamma.inv (by simp [Complex.Gamma_one])
  convert hn.mul hGammaInv using 1
  · funext s
    dsimp only [twoTermMellinZeta, M, B]
    congr 1
    ring
  · simp only [zero_add, Complex.Gamma_one, inv_one, mul_one, zero_mul,
      Complex.cpow_zero, one_mul, M, B]
    rw [twoTermHeatRemainder_mellin_zero_eq, ← Complex.ofReal_log ha.le]
    simp only [twoTermZetaDerivativeValue, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div]
    ring

theorem SpectralControl.twoTermMellinZeta_deriv_zero
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    deriv (twoTermMellinZeta eigenvalue E a) 0 =
      (twoTermZetaDerivativeValue eigenvalue E a : ℂ) :=
  (S.twoTermMellinZeta_hasDerivAt_zero E ha haE).deriv

theorem SpectralControl.twoTermMellinZeta_deriv_zero_im
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue)
    {a : ℝ} (ha : 0 < a) (haE : a ≤ E.time) :
    (deriv (twoTermMellinZeta eigenvalue E a) 0).im = 0 := by
  rw [S.twoTermMellinZeta_deriv_zero E ha haE]
  rfl

theorem constructedZetaContinuation_deriv_zero
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue) :
    deriv (constructedZetaContinuation S E).zeta 0 =
      (twoTermZetaDerivativeValue eigenvalue E E.time : ℂ) :=
  S.twoTermMellinZeta_deriv_zero E E.time_pos le_rfl

end ArithCoh.Archimedean.HeatZetaBridge
