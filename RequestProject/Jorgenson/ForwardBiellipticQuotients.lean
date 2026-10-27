module

public import RequestProject.Jorgenson.ForwardHyperellipticNodalGeometry
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The two genuine elliptic quotients of the hyperelliptic genus-two family

The explicit genus-two smoothing of the preceding branch possesses the
involutions (x,y) |-> (-x,y) and (x,y) |-> (-x,-y).  Their invariant
coordinates supply two honest algebraic quotient curves, rather than
conditional periods or a postulated Fay expansion.

For t away from 0,1,4 the quotients are smooth elliptic curves.  One
quotient remains elliptic at t=0; the other degenerates to a nodal
elliptic curve. The genus and quotient-as-compact-curves assertions
are mathematical geometry not yet certified by these Lean identities.

All Lean proofs in this file remain UNCOMPILED SOURCE DRAFTS.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

/-- Involution quotient by (x,y) -> (-x,y). -/
def plusEllipticCubic (t u : ℂ) : ℂ :=
  (u - t) * (1 - u) * (4 - u)

/-- Involution quotient by (x,y) -> (-x,-y). -/
def minusEllipticQuartic (t u : ℂ) : ℂ :=
  u * (u - t) * (1 - u) * (4 - u)

/-- The invariant algebraic functions of the first involution. -/
def plusEllipticMap (x y : ℂ) : ℂ × ℂ := (x ^ 2, y)

/-- The invariant algebraic functions of the second involution. -/
def minusEllipticMap (x y : ℂ) : ℂ × ℂ := (x ^ 2, x * y)

theorem plusEllipticMap_invariant (x y : ℂ) :
    plusEllipticMap (-x) y = plusEllipticMap x y := by
  simp [plusEllipticMap]

theorem minusEllipticMap_invariant (x y : ℂ) :
    minusEllipticMap (-x) (-y) = minusEllipticMap x y := by
  simp [minusEllipticMap]

theorem plus_involution_preserves_curve (t x y : ℂ) :
    genusTwoEquation t (-x) y = genusTwoEquation t x y := by
  simp [genusTwoEquation, genusTwoSextic_even]

theorem minus_involution_preserves_curve (t x y : ℂ) :
    genusTwoEquation t (-x) (-y) = genusTwoEquation t x y := by
  simp [genusTwoEquation, genusTwoSextic_even]

/-- The plus quotient is the smooth cubic with roots t,1,4. -/
theorem plusEllipticMap_equation (t x y : ℂ)
    (h : genusTwoEquation t x y = 0) :
    (plusEllipticMap x y).2 ^ 2 =
      plusEllipticCubic t (plusEllipticMap x y).1 := by
  have hh : y ^ 2 = genusTwoSextic t x := by
    change y ^ 2 - genusTwoSextic t x = 0 at h
    exact sub_eq_zero.mp h
  simp only [plusEllipticMap, plusEllipticCubic,
    genusTwoSextic, ellipticQuartic] at hh ⊢
  linear_combination hh

/-- The minus quotient is the quartic with roots 0,t,1,4. -/
theorem minusEllipticMap_equation (t x y : ℂ)
    (h : genusTwoEquation t x y = 0) :
    (minusEllipticMap x y).2 ^ 2 =
      minusEllipticQuartic t (minusEllipticMap x y).1 := by
  have hh : y ^ 2 = genusTwoSextic t x := by
    change y ^ 2 - genusTwoSextic t x = 0 at h
    exact sub_eq_zero.mp h
  dsimp [minusEllipticMap, minusEllipticQuartic]
  rw [show (x * y) ^ 2 = x ^ 2 * y ^ 2 by ring, hh]
  simp [genusTwoSextic, ellipticQuartic]
  <;> ring

/-- The minus elliptic quotient has a double root at the pinched fibre. -/
theorem minusEllipticQuartic_at_node (u : ℂ) :
    minusEllipticQuartic 0 u = u ^ 2 * (1 - u) * (4 - u) := by
  simp only [minusEllipticQuartic]
  ring

/-- In contrast, the plus elliptic quotient stays a smooth cubic at t=0. -/
theorem plusEllipticCubic_at_node (u : ℂ) :
    plusEllipticCubic 0 u = u * (1 - u) * (4 - u) := by
  simp only [plusEllipticCubic]
  ring

/-- Restriction of the plus quotient to the elliptic normalization E. -/
theorem plusMap_on_normalization (x v : ℂ)
    (hv : v ^ 2 = ellipticQuartic x) :
    (x * v) ^ 2 = plusEllipticCubic 0 (x ^ 2) := by
  rw [show (x * v) ^ 2 = x ^ 2 * v ^ 2 by ring, hv]
  simp only [plusEllipticCubic, ellipticQuartic]
  ring

/-- Differential of the common quotient coordinate u=x^2. -/
theorem quotient_coordinate_hasDerivAt (x : ℂ) :
    HasDerivAt (fun z : ℂ => z ^ 2) (2 * x) x := by
  convert hasDerivAt_pow 2 x using 1
  push_cast
  ring

/-- Pullback of du/Y is 2*x*dx/y: the regular quotient differential. -/
theorem plus_quotient_differential_coefficient (x y : ℂ) :
    (2 * x) / y = 2 * (x / y) := by
  ring

/-- Pullback of du/W is 2*dx/y on x*y != 0: the degenerating quotient. -/
theorem minus_quotient_differential_coefficient (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * x) / (x * y) = 2 / y := by
  field_simp [hx, hy]
  <;> ring

end ArithCoh.Jorgenson.ForwardHyperelliptic
