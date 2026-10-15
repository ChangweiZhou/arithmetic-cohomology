module

public import RequestProject.Jorgenson.ForwardOriginalEllipticSignedNomeRowsCore
public import RequestProject.Jorgenson.ForwardOriginalIntegerRowAtOneCore
public import RequestProject.Jorgenson.ForwardOriginalOuterRowMajorantsCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Original exponent-one integer residual, its own continuum subtraction, and the phase-sensitive Lambert summand.
Validation status is recorded in the separate source-bound verification receipt.
No Lambert summation, eta value, finite part, or determinant conclusion is asserted here. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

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
    simpa only [Nat.cast_add, Nat.cast_one] using mul_ne_zero hmC hbC
  unfold originalEllipticRowResidual
  rw [originalEllipticPositiveRow_residual_eq_nome a b hb n]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat,
    Complex.div_natCast_re, Complex.div_ofReal_re,
    mul_zero, sub_zero, zero_mul, add_zero]
  push_cast
  field_simp [hm, hb.ne', hmC, hbC, hmb] <;> ring

/-- Crucial original-object identification: the real integer
Epstein residual from the all-b Tannery source equals the genuine
complex cotangent/eta residual in the ACTUAL m-th Fourier row. -/
theorem originalIntegerSpectralRowResidual_one_eq_ellipticRow
    (a b : ℝ) (hb : 0 < b) (m : ℕ) :
    originalIntegerSpectralRowResidual a b 1 m =
      originalEllipticRowResidual a b m := by
  let r : ℝ := originalPositiveFrequencyScale b m
  let u : ℝ := -(((m+1 : ℕ) : ℝ) * a)
  have hr : 0 < r := by
    unfold r originalPositiveFrequencyScale
    exact mul_pos (by positivity) hb
  have hcot :
      (originalRealIntegerShiftRow r 1 u : ℂ) =
        originalEllipticPositiveRow a b m := by
    simpa only [originalEllipticPositiveRow, r,
      originalPositiveFrequencyScale, u, neg_mul] using
      originalRealIntegerShiftRow_one_cast_eq_cotangent r u hr
  have hint := actualRealRowKernel_one_halfIntegral_pos r hr
  unfold originalIntegerSpectralRowResidual originalEllipticRowResidual
  change originalRealIntegerShiftRow r 1 u -
      2 * (∫ x : ℝ in Ioi 0, actualRealRowKernel r 1 x) =
    (originalEllipticPositiveRow a b m -
      (Real.pi : ℂ)/(r : ℂ)).re
  rw [← hcot, Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re,
    Complex.ofReal_re]
  linarith

end ArithCoh.Jorgenson.ForwardElliptic
