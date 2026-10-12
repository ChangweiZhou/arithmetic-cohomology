module

public import RequestProject.Jorgenson.ForwardSquareCompletedMellinEpstein
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The actual Gamma–pi Mellin scale, with its derivative at s=1

The already constructed completed square theta Mellin function agrees
on its convergent real half-line with G(s)*E_square(s), where

  G(z) = (pi : C)^(-z)*Complex.Gamma(z).

We compute G(1) and G'(1) from the ACTUAL Gamma derivative at one,
not a separate normalization field or an assumed Kronecker value:

  G(1) = 1/pi,
  G'(1) = -(log(pi)+EulerGamma)/pi.

This is the missing original-object analytic factor for extracting the
finite part of the genuinely constructed completed Mellin function.

UNCOMPILED SOURCE CANDIDATE ONLY; no Lean/Lake/CI was run.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

private theorem squarePiComplex_ne_zero :
    (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- Actual value of pi^(-z)*Gamma(z) at one. -/
theorem squareMellinScale_one_eq_inv_pi :
    squareMellinScale 1 = ((Real.pi : ℂ))⁻¹ := by
  simpa [squareMellinScale] using squareMellinScale_one

/-- Differentiate the complex pi-power itself, tracking the SIGN in
the exponent -z and the complex logarithm of positive real pi. -/
theorem squarePiNegPower_hasDerivAt_one :
    HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z))
      (-(Complex.log (Real.pi : ℂ)) / (Real.pi : ℂ)) 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := squarePiComplex_ne_zero
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) 1 :=
    (hasDerivAt_id (1 : ℂ)).neg
  have h := hneg.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
  convert h using 1
  · simp [Complex.cpow_neg_one, div_eq_mul_inv]
    ring

/-- Derivative of the ACTUAL Mellin scale at one. The constant
is exactly Mathlib's Euler–Mascheroni constant. -/
theorem squareMellinScale_hasDerivAt_one :
    HasDerivAt squareMellinScale
      (-(Complex.log (Real.pi : ℂ) +
          (Real.eulerMascheroniConstant : ℂ)) / (Real.pi : ℂ)) 1 := by
  have h := squarePiNegPower_hasDerivAt_one.mul
    Complex.hasDerivAt_Gamma_one
  have hpi : (Real.pi : ℂ) ≠ 0 := squarePiComplex_ne_zero
  convert h using 1
  · simp [squareMellinScale, Complex.Gamma_one,
      Complex.cpow_neg_one]
    field_simp [hpi]
    ring

/-- The logarithm of the positive real pi has no hidden complex
branch, essential for the original Quillen/spectral constant. -/
theorem squareMellinScale_deriv_one_realLog :
    deriv squareMellinScale 1 =
      -((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) /
        (Real.pi : ℂ) := by
  rw [squareMellinScale_hasDerivAt_one.deriv]
  rw [← Complex.ofReal_log Real.pi_pos.le]
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardSquareEpstein
