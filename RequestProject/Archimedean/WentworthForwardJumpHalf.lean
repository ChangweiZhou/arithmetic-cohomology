module

public import RequestProject.Archimedean.WentworthConstants_Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Wentworth W08 Corollary 3.6: the EXACT universal one-half constant

On the mean-zero circle, 2|V| has positive spectrum {2n:n>=1}
with REAL multiplicity two (cosine and sine). Consequently its
spectral zeta is Z(s)=2^(1-s) zeta_R(s), and the at-zero data are

  Z(0) = 2*zeta_R(0) = -1,
  Z'(0) = 2*zeta_R'(0) - 2*log 2*zeta_R(0) = -log(pi).

Thus det_zeta(2|V|) = exp(-Z'(0)) = pi, and dividing by
circle length 2*pi gives exactly 1/2.

We formalize ALL endpoint arithmetic and the zero-mode scaling
normalization explicitly. The two published special zeta values
are named premises because the pinned Mathlib source proves
zeta_R(0) but has no checked derivative-at-zero theorem.

This does not assert that the geometric jump operator is trace-class
close to the model or that its determinant is continuous: those are
the genuine forward spectral gaps to be discharged.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

/-- The at-zero value of the model zeta function Z(s)=2^(1-s)zeta(s). -/
def jumpModelZetaZero (zetaZero : ℝ) : ℝ := 2 * zetaZero

/-- Product-rule derivative of the model zeta at zero.
No determinant is defined by the desired value of its ratio. -/
def jumpModelZetaPrimeZero (zetaZero zetaPrimeZero : ℝ) : ℝ :=
  2 * zetaPrimeZero - 2 * Real.log 2 * zetaZero

theorem jumpModelZeta_zero
    (zetaZero : ℝ) (hz : zetaZero = -(1 / 2 : ℝ)) :
    jumpModelZetaZero zetaZero = -1 := by
  simp [jumpModelZetaZero, hz]
  ring

/-- Endpoint logarithm of the zeta determinant of 2|V|.
The special-value premises are the exact classical Riemann zeta
values and NOT an assumed bosonization or jump determinant formula. -/
theorem jumpModelLogDet_eq_logPi
    (zetaZero zetaPrimeZero : ℝ)
    (hz : zetaZero = -(1 / 2 : ℝ))
    (hp : zetaPrimeZero = -(1 / 2 : ℝ) * Real.log (2 * Real.pi)) :
    -(jumpModelZetaPrimeZero zetaZero zetaPrimeZero) =
      Real.log Real.pi := by
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hlog :
      Real.log (2 * Real.pi) =
        Real.log 2 + Real.log Real.pi := by
    exact Real.log_mul htwo hpi
  simp only [jumpModelZetaPrimeZero, hz, hp]
  rw [hlog]
  ring

/-- The exact model determinant is pi, hence the universal
normalized jump determinant/length constant is 1/2.

This is the explicit numerical endpoint of Wentworth Corollary 3.6;
its geometric trace-class approximation remains a separate theorem. -/
theorem jumpModelNormalizedDet_eq_half
    (zetaZero zetaPrimeZero : ℝ)
    (hz : zetaZero = -(1 / 2 : ℝ))
    (hp : zetaPrimeZero = -(1 / 2 : ℝ) * Real.log (2 * Real.pi)) :
    Real.exp (-(jumpModelZetaPrimeZero zetaZero zetaPrimeZero)) /
      (2 * Real.pi) = (1 / 2 : ℝ) := by
  rw [jumpModelLogDet_eq_logPi zetaZero zetaPrimeZero hz hp]
  rw [Real.exp_log Real.pi_pos]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

end ArithCoh.Archimedean.Wentworth
end
