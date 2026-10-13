module

public import RequestProject.Archimedean.WentworthForwardJumpHalf
public import RequestProject.Jorgenson.ForwardRiemannZetaDerivativeZero

/-!
# The Wentworth circle-model constant from the actual Riemann special values

The zero and derivative inputs of the existing real-multiplicity-two model
are now the values of Mathlib's actual Riemann zeta function. The derivative
is supplied by the independently proved Jorgenson scalar theorem, rather
than a square-torus spectral derivative or a paper normalization choice.

This discharges the two special-value premises of the existing model
calculation. Identifying the model determinant limit with the original
geometric primed jump determinant still requires the physical operator,
trace-ideal/Fredholm continuity and zeta comparison theorems.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

theorem jumpModel_riemannZeta_zero_re :
    (riemannZeta 0).re = -(1 / 2 : ℝ) := by
  rw [riemannZeta_zero]
  norm_num

theorem jumpModel_riemannZeta_deriv_zero_re :
    (deriv riemannZeta 0).re = -(1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  have h :=
    ArithCoh.Jorgenson.ForwardRiemannZetaScalar.hasDerivAt_riemannZeta_zero.deriv
  have hlog : (Complex.log (2 * (Real.pi : ℂ))).re = Real.log (2 * Real.pi) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.log_ofReal_re (2 * Real.pi)
  rw [h, Complex.div_ofNat_re, Complex.neg_re, hlog]
  ring

theorem jumpModelLogDet_actualRiemann_eq_logPi :
    -(jumpModelZetaPrimeZero (riemannZeta 0).re (deriv riemannZeta 0).re) =
      Real.log Real.pi :=
  jumpModelLogDet_eq_logPi _ _
    jumpModel_riemannZeta_zero_re jumpModel_riemannZeta_deriv_zero_re

theorem jumpModelNormalizedDet_actualRiemann_eq_half :
    Real.exp (-(jumpModelZetaPrimeZero
      (riemannZeta 0).re (deriv riemannZeta 0).re)) /
        (2 * Real.pi) = (1 / 2 : ℝ) :=
  jumpModelNormalizedDet_eq_half _ _
    jumpModel_riemannZeta_zero_re jumpModel_riemannZeta_deriv_zero_re

end ArithCoh.Archimedean.Wentworth
