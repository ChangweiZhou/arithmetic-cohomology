import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 5(a), p.410: the rational-fibre-limit step

This isolates a nontrivial inference in the printed proof:
  For each rational r with (omega+rF)^2>0, the RR/Minkowski
  effectiveness corollary and Theorem 5(b) yield
    (omega,omega+rF) >= omega^2 / (2g).
  Since (omega+rF)^2 = omega^2 + 2r(omega,F),
  (omega,omega+rF) = omega^2 + r(omega,F),
  and (omega,F)>0, density of rational r forces omega^2>=0 for g>1.

The NEGATIVE-SQUARE conclusion is derived by a genuine rational
interval contradiction, not assumed. The quantified positivity
hEffectiveCanonicalBound remains a geometric predecessor, to be
constructed from the source's corollary to RR, vertical-fibre arithmetic
intersection formulas, and the fully geometric Theorem 5(b).

This is NOT an unconditional proof of canonical self-intersection
positivity on the original surface. Verify with pinned Lean before import.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- Quantitative p.410 rational perturbation lemma.

w = (omega,omega), d = (omega,F)>0 and g>1.
The nontrivial hEffectiveCanonicalBound is precisely the inequality
that comes from RR-effectivity plus the Theorem 5(b) bound applied to
an actual positive multiple of omega+rF. It is NOT equivalent to w>=0:
the lemma derives the latter from rational density.

Unlike a weaker real-r parameterization, this theorem retains the
source's restriction to rational fibre coefficients, so the density
argument is a genuine mathematical step. -/
theorem canonical_square_nonneg_of_rational_effective_bounds
    (w d g : ℝ)
    (hd : 0 < d) (hg : 1 < g)
    (hEffectiveCanonicalBound : ∀ q : ℚ,
      0 < w + 2 * (q : ℝ) * d →
        w + (q : ℝ) * d ≥ w / (2 * g)) :
    0 ≤ w := by
  by_contra hwNot
  have hw : w < 0 := lt_of_not_ge hwNot
  let low : ℝ := -w / (2 * d)
  let high : ℝ := -w * (3 * g - 1) / (4 * g * d)
  have hDenLow : (0 : ℝ) < 2 * d := by positivity
  have hDenHigh : (0 : ℝ) < 4 * g * d := by positivity
  have hGap : 0 < (-w) * (g - 1) :=
    mul_pos (neg_pos.mpr hw) (sub_pos.mpr hg)
  have hProdGap : 0 < (-w) * (2 * d) * (g - 1) := by
    exact mul_pos (mul_pos (neg_pos.mpr hw) hDenLow) (sub_pos.mpr hg)
  have hInterval : low < high := by
    dsimp [low, high]
    apply (div_lt_div_iff₀ hDenLow hDenHigh).2
    nlinarith [hProdGap]
  obtain ⟨q, hLow, hHigh⟩ := exists_rat_btwn hInterval
  have hLowNumerical : -w < (q : ℝ) * (2 * d) := by
    apply (div_lt_iff₀ hDenLow).mp
    exact hLow
  have hHighNumerical :
      (q : ℝ) * (4 * g * d) < -w * (3 * g - 1) := by
    apply (lt_div_iff₀ hDenHigh).mp
    exact hHigh
  have hPositiveSquare : 0 < w + 2 * (q : ℝ) * d := by
    nlinarith [hLowNumerical]
  have hStrictViolation :
      w + (q : ℝ) * d < w / (2 * g) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * g)).2
    nlinarith [hHighNumerical, hGap]
  exact (not_lt_of_ge (hEffectiveCanonicalBound q hPositiveSquare))
    hStrictViolation

end ArithCoh.Faltings.Calculus
