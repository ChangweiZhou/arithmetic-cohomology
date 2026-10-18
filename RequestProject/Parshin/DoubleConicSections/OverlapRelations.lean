import RequestProject.Parshin.DoubleConicSections.Charts
import Mathlib.Tactic

/-!
# Coordinate transformation across the two genuine double-conic charts.

The X=1 chart is the actual two-step AdjoinRoot algebra
  u^2 = 1+z^4,  y^2 = z-a*u.
The Z=1 chart has identical presentation in new coordinates
  w^2 = 1+x^4,  v^2 = x-a*w.

If x is the inverse of z, the proposed coordinate transition is
  x=z^-1,  v=y*x,  w=u*x^2.

This file checks the Z-chart defining relations and exact round-trip
equalities INSIDE the actual X-chart, without appealing to generic
weighted Proj. Constructing the localization homomorphisms and the
scheme-gluing equivalence are deliberately separate obligations.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]


/-- A universal form of the overlap construction: all rings, all coefficient
elements, and no ambient Chart required.  The two transformations are inverse
on coordinates whenever z*x=1.  It can be instantiated in actual localizations
once those are constructed. -/
theorem overlap_universal_coordinate_certificate
    {S : Type*} [CommRing S] (a z u y x : S)
    (hInv : z * x = 1)
    (hU : u ^ 2 = 1 + z ^ 4)
    (hY : y ^ 2 = z - a * u) :
    (u * x ^ 2) ^ 2 = 1 + x ^ 4 ∧
      (y * x) ^ 2 = x - a * (u * x ^ 2) ∧
      x * z = 1 ∧ (y * x) * z = y ∧
      (u * x ^ 2) * z ^ 2 = u := by
  have hzx : z*x^2=x := by
    calc
      z*x^2=(z*x)*x := by ring
      _=x := by rw [hInv]; ring
  have hxz : x*z=1 := by rw [mul_comm]; exact hInv
  refine ⟨?_, ?_, hxz, ?_, ?_⟩
  · calc
      (u*x^2)^2 = u^2*x^4 := by ring
      _ = (1+z^4)*x^4 := by rw [hU]
      _ = x^4+(z*x)^4 := by ring
      _ = x^4+1 := by rw [hInv]; ring
      _ = 1+x^4 := by ring
  · calc
      (y*x)^2 = y^2*x^2 := by ring
      _ = (z-a*u)*x^2 := by rw [hY]
      _ = z*x^2-a*(u*x^2) := by ring
      _ = x-a*(u*x^2) := by rw [hzx]
  · calc
      (y*x)*z = y*(x*z) := by ring
      _ = y := by rw [hxz]; ring
  · calc
      (u*x^2)*z^2 = u*(x*z)^2 := by ring
      _ = u := by rw [hxz]; ring

/-- The Z-chart defining relations hold on the X-chart whenever the
actual coordinate z is inverted. This is a universal algebraic
certificate for the proposed overlap map. -/
theorem opposite_chart_relations_from_inverse
    (a : R) (x : Chart R a)
    (hx : chartZ a * x = 1) :
    (chartU a * x ^ 2) ^ 2 = 1 + x ^ 4 ∧
      (chartY a * x) ^ 2 =
        x - algebraMap R (Chart R a) a * (chartU a * x ^ 2) := by
  let z : Chart R a := chartZ a
  let u : Chart R a := chartU a
  let y : Chart R a := chartY a
  let b : Chart R a := algebraMap R (Chart R a) a
  have hz : z*x^2=x := by
    calc
      z*x^2 = (z*x)*x := by ring
      _ = x := by rw [hx]; ring
  constructor
  · calc
      (u*x^2)^2 = u^2*x^4 := by ring
      _ = (1+z^4)*x^4 := by rw [chart_u_relation a]
      _ = x^4+(z*x)^4 := by ring
      _ = x^4+1 := by rw [hx]; ring
      _ = 1+x^4 := by ring
  · calc
      (y*x)^2 = y^2*x^2 := by ring
      _ = (z-b*u)*x^2 := by rw [chart_y_relation a]
      _ = z*x^2-b*(u*x^2) := by ring
      _ = x-b*(u*x^2) := by rw [hz]

/-- The candidate transition and its formal inverse compose to the
identity on the three generating coordinates, including the
degree-two generator u. These are actual ring equalities, not
unverified diagrams. -/
theorem opposite_chart_roundtrip_from_inverse
    (a : R) (x : Chart R a)
    (hx : chartZ a * x = 1) :
    x * chartZ a = 1 ∧
      (chartY a * x) * chartZ a = chartY a ∧
      (chartU a * x ^ 2) * chartZ a ^ 2 = chartU a := by
  let z : Chart R a := chartZ a
  let u : Chart R a := chartU a
  let y : Chart R a := chartY a
  have hx' : x*z=1 := by rw [mul_comm]; exact hx
  refine ⟨hx', ?_, ?_⟩
  · calc
      (y*x)*z = y*(x*z) := by ring
      _ = y := by rw [hx']; ring
  · calc
      (u*x^2)*z^2 = u*(x*z)^2 := by ring
      _ = u := by rw [hx']; ring

end ArithCoh.Parshin.DoubleConicSections
