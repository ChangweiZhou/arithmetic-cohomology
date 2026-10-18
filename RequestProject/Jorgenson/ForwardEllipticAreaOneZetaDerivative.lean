module

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinFinitePartEta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Genuine arbitrary-tau unit-area scalar spectral zeta derivative

The input is the area-one theta constructed from ORIGINAL Fourier
heat, not an ad hoc "eta determinant" function.

For F(s) the entire regular part of the genuine theta Mellin,
define the regularization explicitly from its analytic continuation:

 Z_area(s)=(4*pi)^(-s) *
          [s*F(s)-1-s/(1-s)]/Gamma(s+1).

We prove independently Z_area(0)=-1, its identification with
the true theta Mellin on the convergence half-plane and, through
the genuine derivative at zero,

 Z_area'(0)=F(1)-1+log(4*pi)-EulerGamma
           =-log(b)-4*log|eta(a+i*b)|.

This is the *unit-area* scalar Laplacian normalization.
The independently heat-defined RAW scalar zeta must still be
connected to it with the exact b^s metric rescaling before
declaring the genuine raw determinant b²|eta|⁴.

No Lean/Lake/CI; source-level mathematical candidate.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Constructed area-one zeta from the ACTUAL area-one
completed Mellin regular part; no determinant value is imposed. -/
def originalAreaOneRegularizedZeta
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  (4*(Real.pi : ℂ))^(-s) *
    (s*originalAreaOneCompletedMellin₀ a b hb s -
      1 - s/(1-s)) / Complex.Gamma (s+1)

theorem originalAreaOneRegularizedZeta_zero
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneRegularizedZeta a b hb 0 = -1 := by
  simp [originalAreaOneRegularizedZeta,Complex.Gamma_one]

/-- The removable zero regularization is identical, when s!=0,
to its original theta Mellin /Gamma expression. -/
theorem originalAreaOneRegularizedZeta_eq_completed
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : s ≠ 0) :
    originalAreaOneRegularizedZeta a b hb s =
      (4*(Real.pi : ℂ))^(-s) *
        originalAreaOneCompletedMellin a b hb s /
          Complex.Gamma s := by
  rw [originalAreaOneRegularizedZeta,
    originalAreaOneCompletedMellin_eq_regularPart,
    Complex.Gamma_add_one s hs]
  have he :
      s*originalAreaOneCompletedMellin₀ a b hb s -
          1 - s/(1-s) =
      s*(originalAreaOneCompletedMellin₀ a b hb s -
          1/s - 1/(1-s)) := by
    rw [mul_sub,mul_sub,mul_one_div_cancel hs,mul_one_div]
  rw [he, ← mul_assoc,
    mul_comm ((4*(Real.pi : ℂ))^(-s)) s,
    mul_assoc,mul_div_mul_left _ _ hs]

/-- The ORIGINAL constructed entire Mellin part is symmetric,
so the finite part at s=1 controls its true value at s=0. -/
theorem originalAreaOneCompletedMellin₀_zero_eq_one
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneCompletedMellin₀ a b hb 0 =
      originalAreaOneCompletedMellin₀ a b hb 1 := by
  simpa using originalAreaOneCompletedMellin₀_functional_equation
    a b hb (1 : ℂ)

theorem originalAreaOneCompletedMellin₀_zero_eq_finitePart
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneCompletedMellin₀ a b hb 0 =
      originalAreaOneCompletedFinitePart a b hb + 1 := by
  rw [originalAreaOneCompletedMellin₀_zero_eq_one a b hb]
  unfold originalAreaOneCompletedFinitePart
  ring

def originalAreaOneZetaNumerator
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  s*originalAreaOneCompletedMellin₀ a b hb s - 1 - s/(1-s)

def originalAreaOneZetaPrefactor (s : ℂ) : ℂ :=
  Complex.exp (-Complex.log (4*(Real.pi : ℂ))*s) *
    (Complex.Gamma (s+1))⁻¹

theorem originalAreaOneZetaNumerator_zero
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneZetaNumerator a b hb 0 = -1 := by
  simp [originalAreaOneZetaNumerator]

theorem originalAreaOneZetaPrefactor_zero :
    originalAreaOneZetaPrefactor 0 = 1 := by
  simp [originalAreaOneZetaPrefactor,Complex.Gamma_one]

theorem originalAreaOneRegularizedZeta_eq_factorized
    (a b : ℝ) (hb : 0 < b) (s : ℂ) :
    originalAreaOneRegularizedZeta a b hb s =
      originalAreaOneZetaPrefactor s *
        originalAreaOneZetaNumerator a b hb s := by
  have hp : (4*(Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold originalAreaOneRegularizedZeta
    originalAreaOneZetaPrefactor originalAreaOneZetaNumerator
  rw [Complex.cpow_def_of_ne_zero hp]
  have he :
      Complex.exp (Complex.log (4*(Real.pi : ℂ)) * -s) =
        Complex.exp (-Complex.log (4*(Real.pi : ℂ))*s) := by
    congr 1
    ring
  rw [he]
  simp only [div_eq_mul_inv]
  ring

/-- Differentiability of the genuine entire Mellin part gives
the true numerator derivative at zero with no Laurent premise. -/
theorem originalAreaOneZetaNumerator_hasDerivAt_zero
    (a b : ℝ) (hb : 0 < b) :
    HasDerivAt (originalAreaOneZetaNumerator a b hb)
      (originalAreaOneCompletedMellin₀ a b hb 0 - 1) 0 := by
  have hF : HasDerivAt (originalAreaOneCompletedMellin₀ a b hb)
      (deriv (originalAreaOneCompletedMellin₀ a b hb) 0) 0 :=
    ((originalAreaOneCompletedMellin₀_differentiable a b hb) 0).hasDerivAt
  have hmul : HasDerivAt
      (fun s : ℂ => s*originalAreaOneCompletedMellin₀ a b hb s)
      (originalAreaOneCompletedMellin₀ a b hb 0) 0 := by
    convert (hasDerivAt_id (0:ℂ)).mul hF using 1 <;> simp
  have hden : HasDerivAt (fun s : ℂ => 1-s) (-1) 0 := by
    simpa only [sub_eq_add_neg] using
      ((hasDerivAt_id (0:ℂ)).neg.const_add 1)
  have hfrac : HasDerivAt (fun s : ℂ => s/(1-s)) 1 0 := by
    convert (hasDerivAt_id (0:ℂ)).div hden
      (by norm_num : (1:ℂ)-0 ≠ 0) using 1 <;> norm_num
  simpa only [originalAreaOneZetaNumerator] using
    (hmul.sub_const 1).sub hfrac

theorem originalAreaOneZetaPrefactor_hasDerivAt_zero :
    HasDerivAt originalAreaOneZetaPrefactor
      (-Complex.log (4*(Real.pi : ℂ)) -
        deriv Complex.Gamma 1) 0 := by
  let L : ℂ := Complex.log (4*(Real.pi : ℂ))
  have hlin : HasDerivAt (fun s : ℂ => -L*s) (-L) 0 :=
    (hasDerivAt_id (0:ℂ)).const_mul (-L)
  have hexp : HasDerivAt
      (fun s : ℂ => Complex.exp (-L*s)) (-L) 0 := by
    simpa using hlin.cexp
  have hgamma : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) 1 :=
    Complex.differentiableAt_Gamma_one.hasDerivAt
  have hshift : HasDerivAt (fun s : ℂ => s+1) 1 0 :=
    (hasDerivAt_id (0:ℂ)).add_const 1
  have hcomp : HasDerivAt (fun s : ℂ => Complex.Gamma (s+1))
      (deriv Complex.Gamma 1) 0 := by
    convert hgamma.comp 0 hshift using 1 <;> simp
  have hinv : HasDerivAt
      (fun s : ℂ => (Complex.Gamma (s+1))⁻¹)
      (-deriv Complex.Gamma 1) 0 := by
    simpa [Complex.Gamma_one] using hcomp.inv (by simp)
  have hprod := hexp.mul hinv
  convert hprod using 1 <;>
    simp [originalAreaOneZetaPrefactor,L,Complex.Gamma_one] <;> ring

/-- Actual derivative of the independently regularized area-one
theta spectral zeta. The zero value is exactly -1. -/
theorem originalAreaOneRegularizedZeta_deriv_zero
    (a b : ℝ) (hb : 0 < b) :
    deriv (originalAreaOneRegularizedZeta a b hb) 0 =
      originalAreaOneCompletedFinitePart a b hb +
        Complex.log (4*(Real.pi : ℂ)) +
          deriv Complex.Gamma 1 := by
  have h := originalAreaOneZetaPrefactor_hasDerivAt_zero.mul
    (originalAreaOneZetaNumerator_hasDerivAt_zero a b hb)
  have hfunc :
      (fun s : ℂ =>
        originalAreaOneZetaPrefactor s *
          originalAreaOneZetaNumerator a b hb s) =
      originalAreaOneRegularizedZeta a b hb := by
    funext s
    exact (originalAreaOneRegularizedZeta_eq_factorized a b hb s).symm
  rw [hfunc] at h
  have hd := h.deriv
  rw [originalAreaOneZetaPrefactor_zero,
    originalAreaOneZetaNumerator_zero a b hb] at hd
  rw [hd,originalAreaOneCompletedMellin₀_zero_eq_finitePart a b hb]
  ring

/-- TRUE eta derivative of the actual normalized-area theta
Mellin continuation, with exact log(b) coefficient. -/
theorem originalAreaOneRegularizedZeta_deriv_zero_eta
    (a b : ℝ) (hb : 0 < b) :
    deriv (originalAreaOneRegularizedZeta a b hb) 0 =
      -((Real.log b : ℝ) : ℂ) -
      4*((Real.log
        ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ) := by
  rw [originalAreaOneRegularizedZeta_deriv_zero a b hb,
    originalAreaOneCompletedFinitePart_eq_eta a b hb,
    Complex.hasDerivAt_Gamma_one.deriv]
  ring

/-- A determinant defined from the TRUE regularized derivative
without prescribing the eta value. This is the area-one spectral
candidate awaiting analytic identification with the raw operator. -/
def originalAreaOneRegularizedDeterminant
    (a b : ℝ) (hb : 0 < b) : ℂ :=
  Complex.exp (-deriv (originalAreaOneRegularizedZeta a b hb) 0)

theorem originalAreaOneRegularizedDeterminant_eq_etaLog
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneRegularizedDeterminant a b hb =
      Complex.exp (((Real.log b : ℝ) : ℂ) +
        4*((Real.log
          ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ)) := by
  rw [originalAreaOneRegularizedDeterminant,
    originalAreaOneRegularizedZeta_deriv_zero_eta a b hb]
  congr 1
  ring

end ArithCoh.Jorgenson.ForwardElliptic
