module

public import RequestProject.Jorgenson.ForwardSquareZetaRegularization
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Tactic.Ring

/-!
# Square-torus Mellin regularization: derivative at the zero mode

The continuation candidate is constructed in ForwardSquareZetaRegularization,
rather than postulated. This file computes its derivative at zero in terms of
the *actual* finite part F(1)-1 from the completed theta Mellin function.

The resulting identity is:
  Z'(0) = (F(1)-1) + log(4*pi) + Gamma'(1).

As Gamma'(1)=-EulerGamma, the missing eta evaluation is precisely
  F(1)-1 = EulerGamma - log(4*pi) - 4 log |eta(i)|.
This final special-value evaluation and the positive Dirichlet
identification are **not** assumed or claimed by this module.

No Lean compilation was requested or performed. Source-level draft only.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

open Complex

theorem squareCompletedMellin₀_zero_eq_one :
    squareCompletedMellin₀ 0 = squareCompletedMellin₀ 1 := by
  simpa using squareCompletedMellin₀_functional_equation (1 : ℂ)

theorem squareCompletedMellin₀_zero_eq_finitePart :
    squareCompletedMellin₀ 0 = squareCompletedFinitePart + 1 := by
  rw [squareCompletedMellin₀_zero_eq_one]
  unfold squareCompletedFinitePart
  ring

def squareZetaNumerator (s : ℂ) : ℂ :=
  s * squareCompletedMellin₀ s - 1 - s / (1 - s)

def squareRegularizationPrefactor (s : ℂ) : ℂ :=
  Complex.exp (-Complex.log (4 * (Real.pi : ℂ)) * s) *
    (Complex.Gamma (s + 1))⁻¹

theorem squareZetaNumerator_zero : squareZetaNumerator 0 = -1 := by
  simp [squareZetaNumerator]

theorem squareRegularizationPrefactor_zero :
    squareRegularizationPrefactor 0 = 1 := by
  simp [squareRegularizationPrefactor, Complex.Gamma_one]

theorem squareRegularizedZeta_eq_factorized (s : ℂ) :
    squareRegularizedZeta s =
      squareRegularizationPrefactor s * squareZetaNumerator s := by
  have hb : (4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  unfold squareRegularizedZeta squareRegularizationPrefactor squareZetaNumerator
  rw [Complex.cpow_def_of_ne_zero hb]
  have he :
      Complex.exp (Complex.log (4 * (Real.pi : ℂ)) * -s) =
        Complex.exp (-Complex.log (4 * (Real.pi : ℂ)) * s) := by
    congr 1
    ring
  rw [he]
  simp only [div_eq_mul_inv]
  ring

theorem squareZetaNumerator_hasDerivAt_zero :
    HasDerivAt squareZetaNumerator (squareCompletedMellin₀ 0 - 1) 0 := by
  have hF : HasDerivAt squareCompletedMellin₀
      (deriv squareCompletedMellin₀ 0) 0 :=
    (squareCompletedMellin₀_differentiable 0).hasDerivAt
  have hmul : HasDerivAt (fun s : ℂ => s * squareCompletedMellin₀ s)
      (squareCompletedMellin₀ 0) 0 := by
    convert (hasDerivAt_id (0 : ℂ)).mul hF using 1 <;> simp
  have hden : HasDerivAt (fun s : ℂ => 1 - s) (-1) 0 := by
    simpa only [sub_eq_add_neg] using
      ((hasDerivAt_id (0 : ℂ)).neg.const_add 1)
  have hfrac : HasDerivAt (fun s : ℂ => s / (1 - s)) 1 0 := by
    convert (hasDerivAt_id (0 : ℂ)).div hden
      (by norm_num : (1 : ℂ) - 0 ≠ 0) using 1 <;> norm_num
  simpa only [squareZetaNumerator] using (hmul.sub_const 1).sub hfrac

theorem squareRegularizationPrefactor_hasDerivAt_zero :
    HasDerivAt squareRegularizationPrefactor
      (-Complex.log (4 * (Real.pi : ℂ)) - deriv Complex.Gamma 1) 0 := by
  let L : ℂ := Complex.log (4 * (Real.pi : ℂ))
  have hlin : HasDerivAt (fun s : ℂ => -L * s) (-L) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-L)
  have hexp : HasDerivAt (fun s : ℂ => Complex.exp (-L * s)) (-L) 0 := by
    simpa using hlin.cexp
  have hgamma : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) 1 :=
    Complex.differentiableAt_Gamma_one.hasDerivAt
  have hshift : HasDerivAt (fun s : ℂ => s + 1) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).add_const 1
  have hcomp : HasDerivAt (fun s : ℂ => Complex.Gamma (s + 1))
      (deriv Complex.Gamma 1) 0 := by
    have hgamma' : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1)
        ((fun s : ℂ => s + 1) 0) := by simpa using hgamma
    simpa [Function.comp_def] using hgamma'.comp (0 : ℂ) hshift
  have hinv : HasDerivAt (fun s : ℂ => (Complex.Gamma (s + 1))⁻¹)
      (-deriv Complex.Gamma 1) 0 := by
    simpa [Complex.Gamma_one] using hcomp.inv (by simp)
  have hprod := hexp.mul hinv
  convert hprod using 1 <;> simp [squareRegularizationPrefactor, L, Complex.Gamma_one]
  <;> ring

/-- Actual derivative of the constructed square-theta analytic function.
No identification with a spectral Dirichlet series is used in the proof. -/
theorem squareRegularizedZeta_deriv_zero :
    deriv squareRegularizedZeta 0 =
      squareCompletedFinitePart +
        Complex.log (4 * (Real.pi : ℂ)) + deriv Complex.Gamma 1 := by
  have h := squareRegularizationPrefactor_hasDerivAt_zero.mul
    squareZetaNumerator_hasDerivAt_zero
  have heq : squareRegularizationPrefactor * squareZetaNumerator =
      squareRegularizedZeta := by
    funext s
    exact (squareRegularizedZeta_eq_factorized s).symm
  rw [heq] at h
  have hd := h.deriv
  rw [squareRegularizationPrefactor_zero, squareZetaNumerator_zero] at hd
  rw [hd, squareCompletedMellin₀_zero_eq_finitePart]
  ring


/-- Explicit Euler-constant normalization: this uses Mathlib's genuine
Gamma derivative at one, rather than introducing an independent constant. -/
theorem squareRegularizedZeta_deriv_zero_euler :
    deriv squareRegularizedZeta 0 =
      squareCompletedFinitePart -
      (Real.eulerMascheroniConstant : ℂ) +
      Complex.log (4 * (Real.pi : ℂ)) := by
  rw [squareRegularizedZeta_deriv_zero,
    Complex.hasDerivAt_Gamma_one.deriv]
  ring

/-- Genuine analytic determinant *candidate* of the constructed square
spectral continuation, not an assumed eta special value. The prior checked
Dirichlet bridge identifies the defining continuation with the positive
square Fourier spectrum on Re(s)>1. -/
def squareZetaRegularizedDeterminant : ℂ :=
  Complex.exp (-deriv squareRegularizedZeta 0)

theorem squareZetaRegularizedDeterminant_eq_finitePart :
    squareZetaRegularizedDeterminant =
      Complex.exp
        ((Real.eulerMascheroniConstant : ℂ) -
          Complex.log (4 * (Real.pi : ℂ)) -
          squareCompletedFinitePart) := by
  rw [squareZetaRegularizedDeterminant,
    squareRegularizedZeta_deriv_zero_euler]
  congr 1
  ring

end ArithCoh.Jorgenson.ForwardThetaGaussian
