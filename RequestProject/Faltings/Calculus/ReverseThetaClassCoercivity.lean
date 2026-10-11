import RequestProject.Faltings.RRToHodgeReverse

/-!
# Faltings 1984 §5 -> §8: theta height to coercive class intersection

The existing reverse Theorem 4(c) proves
  (E,E) = -2[K:Q] * h_NT(E)
from arithmetic Riemann–Roch and the actual metric theta/height
comparison along Eref + nE.

For Theorem 8, merely knowing (E,E) ≤ 0 is insufficient: the class
lattice needs a COERCIVE lower bound. This file derives exactly the
needed quadratic estimate from a quantitative lower bound on the
Néron–Tate height. The original negative intersection conclusion is
an output, not an assumed "Hodge coercivity" axiom.

The remaining geometric inputs are visibly earlier-section:
an independently constructed RR χ formula, the theta-determinant
metric identity, O(n) theta-height asymptotics, and a positive-definite
height norm comparison on the finitely generated Mordell–Weil lattice.

No assertion about actual Jacobian geometry is silently imported here.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- Reuses the previous branch's exact height/intersection comparison
instead of assuming that the degree-zero intersection is coercive. -/
theorem class_intersection_coercive_of_rr_theta
    (I : AdditiveIntersection D)
    (omega Eref E : D) (chi : D → ℝ) (chiO : ℝ)
    (degreeK : ℝ) (thetaHeight : ℕ → ℝ)
    (hNeron metricConstant growthConstant kappa size : ℝ)
    (hDegreeK : 0 < degreeK)
    (hRR : ∀ x : D, chi x = rrQuadratic I omega chiO x)
    (hThetaDegree : ∀ n : ℕ,
      chi (Eref + n • E) = metricConstant - degreeK * thetaHeight n)
    (hThetaGrowth : ∀ n : ℕ,
      |thetaHeight n - (n : ℝ)^2 * hNeron| ≤
        growthConstant * ((n : ℝ) + 1))
    (hNeronCoercive : kappa * size^2 ≤ 2 * degreeK * hNeron) :
    kappa * size^2 ≤ -I.pair E E := by
  have hHeight := hodge_height_identity_of_rr_theta
    I omega Eref E chi chiO degreeK thetaHeight
    hNeron metricConstant growthConstant
    hDegreeK hRR hThetaDegree hThetaGrowth
  rw [hHeight]
  linarith

end ArithCoh.Faltings.Calculus
