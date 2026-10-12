module

public import RequestProject.Archimedean.WentworthReverseCollar49
public import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false

/-!
# Wentworth W08 Lemma 4.9: the actual plumbing-coordinate Jacobian

The two local coefficient expansions in equations (4.10) and (4.11)
are not independent hypotheses. On the noncentral overlap the true
plumbing relation is z₊ * z₋ = t, and hence

  dz₊/dz₋ = -t/z₋².

Consequently a one-form W₊ dz₊ equals W₋ dz₋ exactly when
W₋(z₋) = (-t/z₋²) W₊(t/z₋).

This module proves that the two specific Wentworth expressions obey
the equality with NO asymptotic, supplied transfer map or PDE axiom.
The analytic existence of f,g,h remains Lemma 4.9's separate input.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

/-- The genuine complex derivative of the plumbing coordinate
z₋ ↦ z₊ = t/z₋ on the nonzero overlap. -/
theorem plumbing_coordinate_hasDerivAt
    (t z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => t / w) (-t / z ^ 2) z := by
  simpa [div_eq_mul_inv, mul_neg, neg_mul] using
    ((hasDerivAt_inv hz).const_mul t)

/-- The exact differential-coordinate gluing law between equations
(4.10) and (4.11). At the overlap the analytic argument is the SAME:
z₊ + t/z₊ = z₋ + t/z₋. Hence f and g below denote the same values
in both displayed equations, not arbitrary unrelated germs. -/
theorem collar49_plumbing_transition
    (t z h f g : ℂ) (hz : z ≠ 0) :
    wentworthCollarMinus t z h f g =
      (-t / z ^ 2) *
        wentworthCollarPlus t (t / z) h f g := by
  by_cases ht : t = 0
  · subst t
    simp [wentworthCollarMinus, wentworthCollarPlus]
  · unfold wentworthCollarMinus wentworthCollarPlus
    field_simp [hz, ht]
    ring

/-- The common holomorphic argument of f and g under the plumbing
coordinate exchange. -/
theorem plumbing_analytic_argument_eq
    (t z : ℂ) (hz : z ≠ 0) (ht : t ≠ 0) :
    t / z + t / (t / z) = z + t / z := by
  field_simp [hz, ht]
  ring

/-- Under the same choice of analytic functions f,g,h, the exact
coefficient of the one-form pulled back from the plus chart is the
minus-chart coefficient. This connects both expansions to the
nontrivial holomorphic Jacobian rather than merely to notation. -/
theorem collar49_analytic_germs_glue
    (t z : ℂ) (hz : z ≠ 0) (ht : t ≠ 0)
    (h : ℂ → ℂ) (f g : ℂ × ℂ → ℂ) :
    wentworthCollarMinus t z (h t)
      (f (t, z + t / z)) (g (t, z + t / z)) =
      (-t / z ^ 2) *
      wentworthCollarPlus t (t / z) (h t)
        (f (t, t / z + t / (t / z)))
        (g (t, t / z + t / (t / z))) := by
  rw [plumbing_analytic_argument_eq t z hz ht]
  exact collar49_plumbing_transition t z (h t)
    (f (t, z + t / z)) (g (t, z + t / z)) hz

end ArithCoh.Archimedean.WentworthReverse
end
