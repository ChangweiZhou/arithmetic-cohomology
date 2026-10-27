module

public import RequestProject.Jorgenson.ForwardSphereSpinZetaCore
public import RequestProject.Archimedean.WentworthConstants_Defs

/-!
# Anchoring the parameter ζ'(-1) to Mathlib and to the sphere determinants

The Wentworth constants (`ArithCoh.Archimedean.Wentworth`) keep ζ'(-1) as a
free real parameter `ζd`. This module (DRR_JORGENSON_CONVENTION_RECONCILIATION
§3.3) fixes it as

  ζd := Re (deriv riemannZeta (-1)),

and expresses every genus-zero constant through the actual round-sphere
spectral determinants proved in ForwardSphereZetaContinuationCore and
ForwardSphereSpinZetaCore:

* log ‖det'Δ_S²‖ = 1/2 - 4ζd,   log ‖det D²_S²‖ = -8ζd;
* Wentworth's a(0) = 24ζd - 1 + 2 log 2 + 2 log 2π = -6 log ‖det'Δ_S²‖ + 2 + 2 log 4π;
* Wentworth's c₀ = 6 log ‖det'Δ_S²‖ - 2 - 6 log 2π - 2 log 2;
* the Gillet-Soulé constant log C(g) = (2g-2)(ζ'(-1)/ζ(-1) + 1/2) has real part
  `gilletSouleAg ζd g`, using Mathlib's ζ(-1) = -1/12.

No realness of ζ'(-1) is assumed: all identities are stated for real parts
and norms.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardSphere

/-- The real number ζ'(-1) from Mathlib's Riemann zeta. -/
def zetaPrimeNegOne : ℝ := (deriv riemannZeta (-1)).re

/-- The zeta-regularized determinant det'Δ_S² of the round unit sphere. -/
def sphereLaplaceDeterminant : ℂ := Complex.exp (-deriv sphereZetaContinued 0)

/-- The zeta-regularized determinant det D² of the round unit sphere. -/
def sphereDiracSqDeterminant : ℂ := Complex.exp (-deriv sphereDiracZetaContinued 0)

theorem sphereLaplaceDeterminant_eq :
    sphereLaplaceDeterminant = Complex.exp (1 / 2 - 4 * deriv riemannZeta (-1)) := by
  unfold sphereLaplaceDeterminant
  rw [sphereZetaContinued_hasDerivAt_zero.deriv]
  congr 1
  ring

theorem sphereDiracSqDeterminant_eq :
    sphereDiracSqDeterminant = Complex.exp (-(8 * deriv riemannZeta (-1))) := by
  unfold sphereDiracSqDeterminant
  rw [sphereDiracZetaContinued_hasDerivAt_zero.deriv]

/-- log ‖det'Δ_S²‖ = 1/2 - 4ζ'(-1). -/
theorem log_norm_sphereLaplaceDeterminant :
    Real.log ‖sphereLaplaceDeterminant‖ = 1 / 2 - 4 * zetaPrimeNegOne := by
  rw [sphereLaplaceDeterminant_eq, Complex.norm_exp, Real.log_exp, zetaPrimeNegOne]
  simp [Complex.sub_re, Complex.mul_re]

/-- log ‖det D²_S²‖ = -8ζ'(-1). -/
theorem log_norm_sphereDiracSqDeterminant :
    Real.log ‖sphereDiracSqDeterminant‖ = -8 * zetaPrimeNegOne := by
  rw [sphereDiracSqDeterminant_eq, Complex.norm_exp, Real.log_exp, zetaPrimeNegOne]
  simp [Complex.mul_re]

open ArithCoh.Archimedean.Wentworth in
/-- Wentworth's a(0), equation (19) of the addendum, through the sphere determinant. -/
theorem deligneA0_eq_sphere :
    deligneA0 zetaPrimeNegOne =
      -6 * Real.log ‖sphereLaplaceDeterminant‖ + 2 + 2 * Real.log (4 * Real.pi) := by
  rw [log_norm_sphereLaplaceDeterminant, deligneA0]
  have h2 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have h4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [h2, h4]
  ring

open ArithCoh.Archimedean.Wentworth in
/-- Wentworth's c₀ (2008, Thm 1.3) through the sphere determinant. -/
theorem wC0_eq_sphere :
    wC0 zetaPrimeNegOne =
      6 * Real.log ‖sphereLaplaceDeterminant‖ - 2 - 6 * Real.log (2 * Real.pi) -
        2 * Real.log 2 := by
  rw [log_norm_sphereLaplaceDeterminant, wC0]
  ring

theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [bernoulli_two] at h
  push_cast at h
  rw [h]
  norm_num

open ArithCoh.Archimedean.Wentworth in
/-- F.03: log C(g) = (2g-2)(ζ'(-1)/ζ(-1) + 1/2) is the Gillet-Soulé value. -/
theorem gilletSoule_logC_re (g : ℕ) :
    ((2 * (g : ℂ) - 2) * (deriv riemannZeta (-1) / riemannZeta (-1) + 1 / 2)).re =
      gilletSouleAg zetaPrimeNegOne g := by
  rw [riemannZeta_neg_one]
  have : (2 * (g : ℂ) - 2) * (deriv riemannZeta (-1) / (-1 / 12) + 1 / 2) =
      (1 - (g : ℂ)) * (24 * deriv riemannZeta (-1) - 1) := by
    field_simp; ring
  rw [this, gilletSouleAg, gilletSouleA0, zetaPrimeNegOne]
  simp [Complex.mul_re, Complex.sub_re]

end ArithCoh.Jorgenson.ForwardSphere
