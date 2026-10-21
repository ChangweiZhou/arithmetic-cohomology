import LocalTemperedNativeCoverDivisionMap

/-!+# The original doubling formulas with denominators cleared

These identities use the actual group law of the original Weierstrass
curve. They are polynomial identities in its coordinates after clearing
the tangent denominator, so they can be evaluated on the original
normalization without assuming its inverse lies in that ring.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve WeierstrassCurve.Affine Iut.Anabelian

namespace Iut.SourceFaithful.LocalTemperedNativeCoverDoubleFormula

universe u
variable {k : Type u} [Field k] (E : WeierstrassCurve k)

def tangentDen (x y : k) : k := y - E.toAffine.negY x y

def tangentNum (x y : k) : k :=
  3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y

/-- A nonzero double has a nonvanishing original tangent denominator. -/
theorem tangentDen_ne_zero (P : E.toAffine.Point) (h2 : 2 • P ≠ 0) :
    tangentDen E (ptX P) (ptY P) ≠ 0 := by
  cases P with
  | zero => exact (h2 (nsmul_zero _)).elim
  | some x y hP =>
    intro hd
    have hy : y = E.toAffine.negY x y := sub_eq_zero.mp hd
    apply h2
    rw [two_nsmul, Point.add_self_of_Y_eq hy]

/-- The x-coordinate identity in the original general Weierstrass model. -/
theorem double_x (P : E.toAffine.Point) (h2 : 2 • P ≠ 0) :
    tangentDen E (ptX P) (ptY P) ^ 2 * ptX (2 • P) =
      tangentNum E (ptX P) (ptY P) ^ 2 +
        E.a₁ * tangentNum E (ptX P) (ptY P) * tangentDen E (ptX P) (ptY P) -
        (E.a₂ + 2 * ptX P) * tangentDen E (ptX P) (ptY P) ^ 2 := by
  have hd := tangentDen_ne_zero E P h2
  cases P with
  | zero => exact (h2 (nsmul_zero _)).elim
  | some x y hP =>
    have hy : y ≠ E.toAffine.negY x y := fun he => hd (sub_eq_zero.mpr he)
    have hx : ptX (2 • Point.some x y hP) =
        E.toAffine.addX x x (E.toAffine.slope x x y y) := by
      rw [two_nsmul, Point.add_of_Y_ne hy]
      rfl
    rw [hx, Affine.slope_of_Y_ne rfl hy]
    change (y - E.toAffine.negY x y) ^ 2 *
        ((tangentNum E x y / (y - E.toAffine.negY x y)) ^ 2 +
          E.a₁ * (tangentNum E x y / (y - E.toAffine.negY x y)) - E.a₂ - x - x) = _
    change y - E.toAffine.negY x y ≠ 0 at hd
    simp only [tangentDen, tangentNum, ptX, ptY]
    field_simp [hd]
    <;> ring

/-- The signed y-coordinate identity, retaining all original coefficients. -/
theorem double_y (P : E.toAffine.Point) (h2 : 2 • P ≠ 0) :
    tangentDen E (ptX P) (ptY P) * ptY (2 • P) =
      -tangentNum E (ptX P) (ptY P) * (ptX (2 • P) - ptX P) -
        tangentDen E (ptX P) (ptY P) * ptY P -
        E.a₁ * tangentDen E (ptX P) (ptY P) * ptX (2 • P) -
        E.a₃ * tangentDen E (ptX P) (ptY P) := by
  have hd := tangentDen_ne_zero E P h2
  cases P with
  | zero => exact (h2 (nsmul_zero _)).elim
  | some x y hP =>
    have hy : y ≠ E.toAffine.negY x y := fun he => hd (sub_eq_zero.mpr he)
    have hx : ptX (2 • Point.some x y hP) =
        E.toAffine.addX x x (E.toAffine.slope x x y y) := by
      rw [two_nsmul, Point.add_of_Y_ne hy]
      rfl
    have hy' : ptY (2 • Point.some x y hP) =
        E.toAffine.addY x x y (E.toAffine.slope x x y y) := by
      rw [two_nsmul, Point.add_of_Y_ne hy]
      rfl
    rw [hx, hy', Affine.slope_of_Y_ne rfl hy]
    unfold Affine.addY Affine.negAddY
    change y - E.toAffine.negY x y ≠ 0 at hd
    simp only [tangentDen, tangentNum, Affine.negY, ptX, ptY]
    simp only [Affine.negY] at hd
    field_simp [hd]
    <;> ring

end Iut.SourceFaithful.LocalTemperedNativeCoverDoubleFormula

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleFormula.tangentDen_ne_zero
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleFormula.double_x
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleFormula.double_y
