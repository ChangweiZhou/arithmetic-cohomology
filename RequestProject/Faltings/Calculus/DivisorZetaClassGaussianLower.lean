import RequestProject.Faltings.Calculus.EffectiveDivisorQuadraticBound

/-!
# Faltings 1984 §8 p.421–422: the divisor-class Gaussian lower estimate

This is the precise algebraic step between the p.422 effective-divisor
inequality and the uniform class-lattice summation needed by Theorem 8.

Faltings writes a positive D as D0+E+sum_v lambda_v F_v+C+(f).
The source's lambda is the POSITIVE SIGN sum of the archimedean
integrals of log||f|| (printed p.421); expansion of (D,D)+d(D,omega)>=0
then gives

  (D0+E)^2+2*g*d*lambda+d*(omega,D0+E)>=0.

This module derives the strong negative-quadratic lower bound
  lambda >= - E^2/(2gd) - [linear terms in E + constant]/(2gd).

It relies on the existing symmetric biadditive arithmetic intersection
interface, not an axiom of Gaussian decay or any spectral zeta theorem.
The source geometrical decomposition and the negative definiteness
of E^2 still must be produced/instantiated on the original curve.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

/-- Literal p.422 expansion. This already isolates the negative
self-intersection -E² with NO assumed conclusion about the class lower
bound; hEffective is Faltings's previous effective-divisor inequality
after the still-open geometric decomposition. -/
theorem divisorClass_gaussian_cross_bound
    {G : Type*} [AddCommGroup G]
    (I : AdditiveIntersection G)
    (D₀ E ω : G) (g d lambda : ℝ)
    (hEffective : 0 ≤ I.pair (D₀ + E) (D₀ + E) +
      2 * g * d * lambda + d * I.pair ω (D₀ + E)) :
    -I.pair E E ≤ 2 * g * d * lambda +
        2 * I.pair D₀ E + d * I.pair ω E +
        I.pair D₀ D₀ + d * I.pair ω D₀ := by
  have hSquare :
      I.pair (D₀ + E) (D₀ + E) =
        I.pair D₀ D₀ + 2 * I.pair D₀ E + I.pair E E := by
    rw [I.add_left, I.add_right, I.add_right, I.symm E D₀]
    ring
  have hOmega : I.pair ω (D₀ + E) =
      I.pair ω D₀ + I.pair ω E := I.add_right ω D₀ E
  rw [hSquare, hOmega] at hEffective
  linarith

/-- Exactly the p.421 Gaussian suppression formula, with the fixed
constant and E-linear term displayed separately. The sign and 2gd
coefficient are checked against printed p.422, not guessed from a
rearranged spectral determinant formula. -/
theorem divisorClass_gaussian_lambda_lower
    {G : Type*} [AddCommGroup G]
    (I : AdditiveIntersection G)
    (D₀ E ω : G) (g d lambda : ℝ)
    (hg : 0 < g) (hd : 0 < d)
    (hEffective : 0 ≤ I.pair (D₀ + E) (D₀ + E) +
      2 * g * d * lambda + d * I.pair ω (D₀ + E)) :
    (-I.pair E E -
      (2 * I.pair D₀ E + d * I.pair ω E +
        I.pair D₀ D₀ + d * I.pair ω D₀)) / (2 * g * d) ≤ lambda := by
  have hgd : 0 < 2 * g * d := by positivity
  have hCross := divisorClass_gaussian_cross_bound
    I D₀ E ω g d lambda hEffective
  apply (div_le_iff₀ hgd).2
  nlinarith [hCross]

end ArithCoh.Faltings.Calculus
