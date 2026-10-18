module

public import RequestProject.Jorgenson.ForwardEllipticComplexLambertEta
public import RequestProject.Jorgenson.ForwardEllipticGeneralKroneckerRows
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# The genuine original elliptic Fourier row correction at s=1

This file goes beyond an independent eta product identity:
each term on the left is the real part of the ORIGINAL shifted
reciprocal-quadratic Fourier row, with its independently established
continuum integral pi/(m*b) subtracted. The existing cotangent source
supplies the phase-sensitive row formula for shift -m*a. The new
complex Lambert/eta source sums these genuine residuals.

For tau=a+i*b, b>0, write q=exp(2*pi*i*tau). Then

  R_m(1) = sum_(n in Z) 1/[(n-m*a)^2+(m*b)^2] - pi/(m*b)
         = 2*pi/(m*b)*Re(q^m/(1-q^m)).
  2*sum_(m>=1) R_m(1)
         = -4*pi/b*log|eta(tau)| - pi^2/3.

No Epstein finite part or regularized determinant has been installed
as a premise. The residual s->1 limit is a DIFFERENT remaining
analytic producer (shift-uniform summability for s near one).
Uncompiled source-level candidate; no CI.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

/-- The original m-th shifted Fourier row MINUS ITS OWN continuum
integral, at the actual spectral exponent s=1. -/
def originalEllipticRowResidual (a b : ℝ) (n : ℕ) : ℝ :=
  (originalEllipticPositiveRow a b n -
    (Real.pi : ℂ) /
      ((((n + 1 : ℕ) : ℝ) * b : ℝ) : ℂ)).re

/-- The original Fourier residual is the real part of the
complex Lambert summand, with its EXACT geometric prefactor. -/
theorem originalEllipticRowResidual_eq_lambert
    (a b : ℝ) (hb : 0 < b) (n : ℕ) :
    originalEllipticRowResidual a b n =
      (2 * Real.pi / b) *
        ((originalEllipticNome a b ^ (n + 1) /
            (1 - originalEllipticNome a b ^ (n + 1))) /
          (((n + 1 : ℕ) : ℂ))).re := by
  have hm : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hbC : (b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hb.ne'
  have hmC : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast hm
  have hmb : (((((n + 1 : ℕ) : ℝ) * b : ℝ) : ℂ)) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hbC
  unfold originalEllipticRowResidual
  rw [originalEllipticPositiveRow_residual_eq_nome a b hb n]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_natCast_re, Complex.div_ofReal_re,
    mul_zero, sub_zero]
  push_cast
  field_simp [hm, hb.ne', hmC, hbC, hmb]
  simp only [Complex.re_ofNat]
  ring

/-- Summability of the actual original shifted m-row correction
is a consequence of the COMPLEX nome geometric majorant, not a
generalized square-lattice monotonicity assumption. -/
theorem originalEllipticRowResidual_summable
    (a b : ℝ) (hb : 0 < b) :
    Summable (originalEllipticRowResidual a b) := by
  let q := originalEllipticNome a b
  have hl : Summable (fun n : ℕ =>
      (q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))) :=
    elliptic_lambert_summable q
      (originalEllipticNome_norm_lt_one a b hb)
  have hreal : Summable (fun n : ℕ =>
      ((q ^ (n + 1) / (1 - q ^ (n + 1))) /
        (((n + 1 : ℕ) : ℂ))).re) :=
    Complex.reCLM.summable hl
  have hscaled := hreal.mul_left (2 * Real.pi / b)
  convert hscaled using 1
  ext n
  exact originalEllipticRowResidual_eq_lambert a b hb n

/-- The actual ORIGINAL shifted Fourier row correction, summed
over both signs of the transverse frequency, has the exact eta
normalization including the otherwise easy-to-lose -pi^2/3. -/
theorem originalEllipticTwoSidedRowResidual_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    2 * (∑' n : ℕ, originalEllipticRowResidual a b n) =
      -(4 * Real.pi / b) *
          Real.log ‖ModularForm.eta (originalEllipticTau a b)‖ -
        Real.pi ^ 2 / 3 := by
  have hrow :
      (∑' n : ℕ, originalEllipticRowResidual a b n) =
        (2 * Real.pi / b) *
          (∑' n : ℕ,
            ((originalEllipticNome a b ^ (n + 1) /
                (1 - originalEllipticNome a b ^ (n + 1))) /
              (((n + 1 : ℕ) : ℂ))).re) := by
    calc
      _ = ∑' n : ℕ, (2 * Real.pi / b) *
          ((originalEllipticNome a b ^ (n + 1) /
              (1 - originalEllipticNome a b ^ (n + 1))) /
            (((n + 1 : ℕ) : ℂ))).re := by
              apply tsum_congr
              intro n
              exact originalEllipticRowResidual_eq_lambert a b hb n
      _ = _ := tsum_mul_left
  rw [hrow,originalElliptic_lambert_real_eq_eta a b hb]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp [hb0]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
