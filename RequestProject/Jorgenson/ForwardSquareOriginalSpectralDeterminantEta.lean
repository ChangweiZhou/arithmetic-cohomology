module

public import RequestProject.Jorgenson.ForwardSquareCompletedMellinFinitePartEta
public import RequestProject.Jorgenson.ForwardSquareMellinDerivative
public import RequestProject.Jorgenson.ForwardSquareEtaLambertBridge
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-!
# The genuine Euclidean square-torus scalar spectral determinant

This is an intended end-to-end square analytic endpoint, not a
fresh definition of a desired constant.

Its actual inputs are:
* The original closed complex-torus scalar Laplacian's nonzero Fourier
  spectrum and one removed zero mode, from the existing spectral source.
* The constructed square theta Mellin continuation and genuine
  square Epstein first Kronecker limit (on real s>1).
* The value of the constructed entire Mellin finite part, obtained
  by differentiating the ORIGINAL Gamma-pi scaling at one.
* The actual Dedekind eta(i), supplied by Mathlib, including
  eta nonvanishing on the upper half-plane.

The scalar Euclidean square formula is

  Z'_square(0) = -4*log|eta(i)|
  det'(Delta_square) = exp(-Z'_square(0)) = |eta(i)|^4.

This is NOT a statement about an arbitrary flat complex torus,
the Dolbeault/Quillen determinant convention, a family-curvature
comparison, or Jorgenson's canonical global metric isometry.

UNCOMPILED LEAN PROOF CANDIDATE. No CI, Lake, or Lean invocation.
-/

@[expose] public noncomputable section

open Complex
open ArithCoh.Jorgenson.ForwardThetaGaussian
open ArithCoh.Jorgenson.ForwardKronecker

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

/-- The derivative of the ACTUALLY CONSTRUCTED spectral-zeta
continuation, in the scale of eigenvalues 4*pi²(m²+n²). -/
theorem squareRegularizedZeta_deriv_zero_eq_eta :
    deriv squareRegularizedZeta 0 =
      -4 * ((Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ) := by
  rw [squareRegularizedZeta_deriv_zero_euler,
    squareCompletedFinitePart_eq_eta]
  ring

/-- The original modular Dedekind eta does not vanish at i; it
is NOT made nonzero by an extra ad hoc hypothesis. -/
theorem squareEta_at_i_ne_zero :
    ModularForm.eta Complex.I ≠ 0 := by
  have hUpper : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa only [squareEtaPeriod_coe] using squareEtaPeriod.property
  exact ModularForm.eta_ne_zero hUpper

theorem squareEta_at_i_norm_pos :
    0 < ‖ModularForm.eta Complex.I‖ :=
  norm_pos_iff.mpr squareEta_at_i_ne_zero

/-- The exponential of the eta logarithm equals its REAL fourth
power. The actual modular eta does not vanish, so Real.exp_log
uses the correct positive norm and there is no branch choice. -/
theorem squareEta_realLog_four_exp :
    Complex.exp
      (4 * ((Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ)) =
      (((‖ModularForm.eta Complex.I‖ : ℝ) ^ 4) : ℂ) := by
  calc
    Complex.exp (4 * ((Real.log ‖ModularForm.eta Complex.I‖ : ℝ) : ℂ)) =
        ((Real.exp (4 * Real.log ‖ModularForm.eta Complex.I‖) : ℝ) : ℂ) := by
      push_cast
      simp
    _ = (((Real.exp (Real.log ‖ModularForm.eta Complex.I‖)) ^ 4 : ℝ) : ℂ) := by
      rw [show (4 : ℝ) * Real.log ‖ModularForm.eta Complex.I‖ =
        (4 : ℕ) * Real.log ‖ModularForm.eta Complex.I‖ by norm_num,
        Real.exp_nat_mul]
    _ = (((‖ModularForm.eta Complex.I‖ : ℝ) ^ 4) : ℂ) := by
      rw [Real.exp_log squareEta_at_i_norm_pos]

/-- The actual original square Euclidean scalar spectral determinant
equals the fourth power of Mathlib's genuine modular eta norm.

The left-hand side is the PREEXISTING definition exp(-Z'(0)),
not a new variable set equal to eta. -/
theorem squareZetaRegularizedDeterminant_eq_eta :
    squareZetaRegularizedDeterminant =
      (((‖ModularForm.eta Complex.I‖ : ℝ) ^ 4) : ℂ) := by
  unfold squareZetaRegularizedDeterminant
  rw [squareRegularizedZeta_deriv_zero_eq_eta]
  convert squareEta_realLog_four_exp using 1
  ring

/-- Positivity of the genuine regularized square spectral
determinant follows from the eta nonvanishing, without a
separate positivity axiom about spectral regularization. -/
theorem squareZetaRegularizedDeterminant_re_pos :
    0 < squareZetaRegularizedDeterminant.re := by
  rw [squareZetaRegularizedDeterminant_eq_eta]
  simpa using pow_pos squareEta_at_i_norm_pos 4

end ArithCoh.Jorgenson.ForwardSquareEpstein
