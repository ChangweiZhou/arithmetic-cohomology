module

public import RequestProject.Jorgenson.ForwardGenusOneDeligneConstant
public import RequestProject.Archimedean.WentworthConstants_Defs

/-!
# Genus-one consistency of Wentworth's constants with the spectral side

Wentworth's addendum, for a genus-g surface with Arakelov metric:

  (2)        δ(M) = c_g - 6 log(λ(M) det Im Ω),
  Prop 3.3   a(g) + c_g + 4(g+1) log 2π = 0,     c₁ = -8 log 2π.

In genus one this module checks both against the spectral objects of this
branch:

* Prop 3.3 holds with the Definition-3.2 value a(1) = 0 proved in
  ForwardGenusOneDeligneConstant (for every value of the ζ'(-1) parameter,
  since c₁ does not involve it);
* with Faltings' explicit genus-one value of his δ-invariant,
    δ(E) = -log((Im τ)⁶ |η(τ)|²⁴) - 8 log 2π     (Faltings 1984, named input),
  equation (2) holds with λ(M) det Im Ω = Det*Δ_Ar = b|η(τ)|⁴ taken from the
  checked Arakelov determinant, not from a formula for λ.
-/

@[expose] public noncomputable section

open Real

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Archimedean.Wentworth

/-- Faltings' explicit genus-one δ-invariant (named input, Faltings 1984):
δ(E) = -log((Im τ)⁶ |η|²⁴) - 8 log 2π. -/
def faltingsDeltaGenusOne (a b : ℝ) : ℝ :=
  -Real.log (b ^ 6 * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 24) -
    8 * Real.log (2 * π)

/-- Prop 3.3 at g = 1 with the spectral a(1) = 0. -/
theorem wentworth_prop33_genusOne (ζd a b : ℝ) (hb : 0 < b) (c : ArithCoh.Jorgenson.ForwardFlatTorus.SpinDoubleCoverKind) :
    genusOneDeligneDefect a b hb c + wCg ζd 1 + 4 * ((1 : ℝ) + 1) * Real.log (2 * π) = 0 := by
  rw [genusOneDeligneDefect_eq_zero, wCg, wC1]
  push_cast
  ring

/-- Equation (2) in genus one: δ = c₁ - 6 log(λ(M) det Im Ω), with
λ(M) det Im Ω read off the checked Arakelov determinant. -/
theorem wentworth_eq2_genusOne (ζd a b : ℝ) (hb : 0 < b) :
    faltingsDeltaGenusOne a b =
      wCg ζd 1 - 6 * Real.log ((genusOneFaltingsLambda a b hb).re * b) := by
  have hτ : 0 < (originalEllipticTau a b).im := by rw [tau_im]; exact hb
  have hE := eta_norm_pos hτ
  have hlam : (genusOneFaltingsLambda a b hb).re =
      ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4 := by
    rw [genusOneFaltingsLambda_eq, Complex.ofReal_re]
  rw [hlam, faltingsDeltaGenusOne, wCg, wC1]
  have h6 : b ^ 6 * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 24 =
      (‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4 * b) ^ 6 := by ring
  rw [h6, Real.log_pow]
  push_cast
  ring

/-- The same statement through the Arakelov determinant directly. -/
theorem faltingsDeltaGenusOne_eq_arakelovDeterminant (a b : ℝ) (hb : 0 < b) :
    faltingsDeltaGenusOne a b =
      -6 * Real.log (arakelovEllipticScalarDeterminant a b hb).re - 8 * Real.log (2 * π) := by
  rw [arakelovEllipticScalarDeterminant_eq_eta, Complex.ofReal_re, faltingsDeltaGenusOne]
  have h6 : b ^ 6 * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 24 =
      (b * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4) ^ 6 := by ring
  rw [h6, Real.log_pow]
  push_cast
  ring

end ArithCoh.Jorgenson.ForwardElliptic
