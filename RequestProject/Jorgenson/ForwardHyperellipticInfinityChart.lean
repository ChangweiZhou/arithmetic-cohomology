module

public import RequestProject.Jorgenson.ForwardHyperellipticAffineJacobian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Explicit infinity patch for the actual degree-six hyperelliptic family

The affine equation y²=(x²-t)(1-x²)(4-x²) is not a compact curve.
Set u=1/x and w=y/x³ on the overlap x≠0. This is the second affine chart
of the standard double-cover compactification of the x-line.

The exact overlap equation and the two smooth points above x=∞ are given
below. This is local original-equation geometry, NOT a Lean proof of
scheme gluing, compactness, analytic plumbing, an A/B homology marking,
or the period/characteristic comparison.

No Lean compilation was run; source-level candidate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

def genusTwoInfinitySextic (t u : ℂ) : ℂ :=
  (1 - t * u ^ 2) * (u ^ 2 - 1) * (4 * u ^ 2 - 1)

def genusTwoInfinityEquation (t u w : ℂ) : ℂ :=
  w ^ 2 - genusTwoInfinitySextic t u

/-- The exact overlap, with coordinate transition u=1/x, w=y/x³. -/
theorem genusTwo_infinity_chart_transition (t x y : ℂ) (hx : x ≠ 0) :
    genusTwoEquation t x y / x ^ 6 =
      genusTwoInfinityEquation t (1 / x) (y / x ^ 3) := by
  unfold genusTwoEquation genusTwoSextic ellipticQuartic
    genusTwoInfinityEquation genusTwoInfinitySextic
  field_simp [hx]
  ring

/-- On the original curve, the transition point satisfies the
compactifying chart equation. -/
theorem genusTwo_infinity_chart_on_curve (t x y : ℂ)
    (hx : x ≠ 0) (hcurve : genusTwoEquation t x y = 0) :
    genusTwoInfinityEquation t (1 / x) (y / x ^ 3) = 0 := by
  rw [← genusTwo_infinity_chart_transition t x y hx, hcurve]
  simp

theorem genusTwo_infinity_fibre_at_zero (t : ℂ) :
    genusTwoInfinitySextic t 0 = 1 := by
  norm_num [genusTwoInfinitySextic]

theorem genusTwo_infinity_plus (t : ℂ) :
    genusTwoInfinityEquation t 0 1 = 0 := by
  simp [genusTwoInfinityEquation, genusTwo_infinity_fibre_at_zero]

theorem genusTwo_infinity_minus (t : ℂ) :
    genusTwoInfinityEquation t 0 (-1) = 0 := by
  simp [genusTwoInfinityEquation, genusTwo_infinity_fibre_at_zero]

theorem genusTwo_infinity_points_distinct : (1 : ℂ) ≠ -1 := by
  norm_num

/-- The w-partial of w²-f_t(u) is nonzero at every point above u=0:
both points at infinity are nonsingular for every complex parameter t. -/
theorem genusTwo_infinity_wJacobian_ne_zero (t w : ℂ)
    (hcurve : genusTwoInfinityEquation t 0 w = 0) :
    2 * w ≠ 0 := by
  have hw : w ^ 2 = (1 : ℂ) := by
    have hh : w ^ 2 = genusTwoInfinitySextic t 0 :=
      sub_eq_zero.mp hcurve
    simpa [genusTwo_infinity_fibre_at_zero] using hh
  have hn : w ≠ 0 := by
    intro hz
    have hh : (0 : ℂ) = 1 := by simpa [hz] using hw
    norm_num at hh
  exact mul_ne_zero (by norm_num) hn

end ArithCoh.Jorgenson.ForwardHyperelliptic
