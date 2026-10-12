import RequestProject.Faltings.Calculus.DivisorZetaClassGaussianLower
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Faltings 1984, §8, printed pp.421–422: coercive Gaussian suppression.

This is the missing algebraic passage from the exact quadratic bound proved
in DivisorZetaClassGaussianLower to a *coercive* norm-squared estimate on
the divisor-class lattice.

The actual geometric obligations are explicit, not assumed solved:
  1. -⟨E,E⟩ ≥ kappa * ||E||² on the Mordell–Weil/class lattice (§5);
  2. the E-linear intersection term has an upper bound B*||E||;
  3. the constant term has an upper bound C;
  4. the p.422 effective-divisor inequality for the source divisor D.

The conclusion is obtained by completing the square: no Gaussian bound
or negative-definiteness conclusion is stored as a structure field.
A further geometry-of-numbers argument must sum these exponential bounds
uniformly over all divisor classes (not proved here).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

/-- The source's affine-in-E error is harmless once the actual
Hodge form is coercive: an explicit square-completion estimate. -/
theorem divisorClass_lambda_coercive
    {G : Type*} [AddCommGroup G]
    (I : AdditiveIntersection G) (D₀ E ω : G)
    (g d lambda kappa B C size : ℝ)
    (hg : 0 < g) (hd : 0 < d) (hk : 0 < kappa)
    (hHodge : kappa * size ^ 2 ≤ -I.pair E E)
    (hLinear : 2 * I.pair D₀ E + d * I.pair ω E ≤ B * size)
    (hConstant : I.pair D₀ D₀ + d * I.pair ω D₀ ≤ C)
    (hEffective : 0 ≤ I.pair (D₀ + E) (D₀ + E) +
      2 * g * d * lambda + d * I.pair ω (D₀ + E)) :
    ((kappa / 2) * size ^ 2 - (B ^ 2 / (2 * kappa) + C)) /
      (2 * g * d) ≤ lambda := by
  have hSquare : 0 ≤ (kappa * size - B) ^ 2 := sq_nonneg _
  have hComplete :
      (kappa / 2) * size ^ 2 - B ^ 2 / (2 * kappa) ≤
        kappa * size ^ 2 - B * size := by
    have hIdentity :
        kappa * size ^ 2 - B * size =
          (kappa / 2) * size ^ 2 - B ^ 2 / (2 * kappa) +
            (kappa * size - B) ^ 2 / (2 * kappa) := by
      field_simp [ne_of_gt hk] <;> ring
    rw [hIdentity]
    exact le_add_of_nonneg_right
      (div_nonneg hSquare (by positivity))
  have hCross := divisorClass_gaussian_cross_bound
    I D₀ E ω g d lambda hEffective
  have hNum :
      (kappa / 2) * size ^ 2 - (B ^ 2 / (2 * kappa) + C)
        ≤ 2 * g * d * lambda := by
    have hLower :
        kappa * size ^ 2 - B * size - C ≤
          -I.pair E E -
            (2 * I.pair D₀ E + d * I.pair ω E +
              I.pair D₀ D₀ + d * I.pair ω D₀) := by
      linarith [hHodge, hLinear, hConstant]
    linarith [hComplete, hLower, hCross]
  exact (div_le_iff₀ (by positivity : 0 < 2 * g * d)).2 (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hNum)

/-- The actual Dirichlet summand inherits an explicit Gaussian
majorant after completing the square. This only requires s*r ≥ 0
and the independently derived p.422 lower estimate. -/
theorem divisorClass_exp_gaussian_bound
    (s r lambda quadratic constant : ℝ)
    (hsr : 0 ≤ s * r)
    (hLower : quadratic - constant ≤ lambda) :
    Real.exp (-(s * r) * lambda) ≤
      Real.exp (-(s * r) * quadratic + (s * r) * constant) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hLower hsr
  nlinarith

end ArithCoh.Faltings.Calculus
