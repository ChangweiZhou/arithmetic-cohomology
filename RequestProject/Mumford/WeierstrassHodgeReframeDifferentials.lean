module

public import RequestProject.Mumford.WeierstrassAffineKahler
public import RequestProject.Mumford.WeierstrassFullCoordinateNormalization

/-!
# Original Weierstrass residue equations under integral chart translations

The full coefficient-discriminant covariance in
`WeierstrassFullCoordinateNormalization` is insufficient on its own to
identify the **geometric Hodge differential**.  Here we prove the other
Jacobian coefficient (the x-partial, complementary to the previously
proved vertical Jacobian), and transport both genuine Kähler residue
equations through the unipotent coordinate changes

  x_old = x + r,
  y_old = y + s*x + t.

The derivation is the *actual* universal derivation `D R S` into
`Omega[S/R]`, not a formal differential symbol.  The vanishing of
`D r`, `D s`, and `D t` is explicitly recorded; these conditions
hold when the parameters come from the base algebra R.

All identities are integral, including characteristics 2 and 3.
No partial derivative is inverted.  The same original one-form
satisfies both transported equations; the shear creates the forced
extra `s * J` term in the horizontal Jacobian.

Scope: local differential compatibility for the actual Weierstrass
coefficient formulas.  This does **not** construct the scheme-level
coordinate isomorphism, global Hodge determinant, exponent-13 Mumford
section, its vertical orders, or a Quillen comparison.

SOURCE CANDIDATE ONLY: not Lean-compiled or kernel-audited.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open KaehlerDifferential

namespace ArithCoh.Mumford.WeierstrassChart

section AlgebraicJacobians

variable {S : Type*} [CommRing S]

/-- The original horizontal Weierstrass residue coefficient:
minus the x-partial of the actual defining equation. -/
def horizontalJacobian (a : WeierstrassChart S) (x y : S) : S :=
  3 * x ^ 2 + 2 * a.a2 * x + a.a4 - a.a1 * y

/-- Transport of the original vertical Jacobian under x-translation. -/
theorem verticalJacobian_xTranslate (a : WeierstrassChart S) (r x y : S) :
    verticalJacobian a (x + r) y =
      verticalJacobian (xTranslate a r) x y := by
  dsimp [verticalJacobian, xTranslate]
  ring

/-- The other original residue coefficient under x-translation.
There is no correction term, since y is unchanged. -/
theorem horizontalJacobian_xTranslate (a : WeierstrassChart S) (r x y : S) :
    horizontalJacobian a (x + r) y =
      horizontalJacobian (xTranslate a r) x y := by
  dsimp [horizontalJacobian, xTranslate]
  ring

/-- The original vertical residue coefficient under the full y-shear. -/
theorem verticalJacobian_yTranslate (a : WeierstrassChart S) (s t x y : S) :
    verticalJacobian a x (y + s * x + t) =
      verticalJacobian (yTranslate a s t) x y := by
  dsimp [verticalJacobian, yTranslate]
  ring

/-- The x-partial has the *essential* shear correction `s J`.
This is why transforming only the vertical equation is insufficient. -/
theorem horizontalJacobian_yTranslate (a : WeierstrassChart S) (s t x y : S) :
    horizontalJacobian a x (y + s * x + t) =
      horizontalJacobian (yTranslate a s t) x y +
        s * verticalJacobian (yTranslate a s t) x y := by
  dsimp [horizontalJacobian, verticalJacobian, yTranslate]
  ring

/-- Weighted scaling of the x-partial, complementing the existing
`verticalJacobian_reframe` normalization of the y-partial. -/
theorem horizontalJacobian_scale (a : WeierstrassChart S) (u x y : S) :
    horizontalJacobian (scale a u) (u ^ 2 * x) (u ^ 3 * y) =
      u ^ 4 * horizontalJacobian a x y := by
  dsimp [horizontalJacobian, scale]
  ring

theorem verticalJacobian_scale (a : WeierstrassChart S) (u x y : S) :
    verticalJacobian (scale a u) (u ^ 2 * x) (u ^ 3 * y) =
      u ^ 3 * verticalJacobian a x y := by
  dsimp [verticalJacobian, scale]
  ring

end AlgebraicJacobians

section ActualKaehlerDifferentials

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Genuine universal derivation of the shifted original x-coordinate,
for a parameter constant over the base. -/
theorem d_xTranslate (r x : S)
    (hr : KaehlerDifferential.D R S r = 0) :
    KaehlerDifferential.D R S (x + r) = KaehlerDifferential.D R S x := by
  rw [map_add, hr, add_zero]

/-- Genuine universal derivation of y + sx + t.  The s*dx term
corresponds exactly to the extra s*J term above. -/
theorem d_yTranslate (s t x y : S)
    (hs : KaehlerDifferential.D R S s = 0)
    (ht : KaehlerDifferential.D R S t = 0) :
    KaehlerDifferential.D R S (y + s * x + t) =
      KaehlerDifferential.D R S y + s • KaehlerDifferential.D R S x := by
  rw [map_add, map_add, (KaehlerDifferential.D R S).leibniz, hs, ht]
  simp

/-- Both true original Kähler residue equations transport through an
x-translation, using exactly the SAME one-form, with no free unit. -/
theorem residue_equations_xTranslate
    (a : WeierstrassChart S) (r x y : S)
    (hr : KaehlerDifferential.D R S r = 0)
    (omega : Ω[S⁄R])
    (hJ : verticalJacobian (xTranslate a r) x y • omega =
      KaehlerDifferential.D R S x)
    (hG : horizontalJacobian (xTranslate a r) x y • omega =
      KaehlerDifferential.D R S y) :
    verticalJacobian a (x + r) y • omega = KaehlerDifferential.D R S (x + r) ∧
      horizontalJacobian a (x + r) y • omega = KaehlerDifferential.D R S y := by
  constructor
  · rw [verticalJacobian_xTranslate, d_xTranslate r x hr]
    exact hJ
  · rw [horizontalJacobian_xTranslate]
    exact hG

/-- Both true original Kähler residue equations transport through an
integral y-shear and translation. The corrected horizontal coefficient
and the derivative of y+s*x+t coincide on the SAME form. -/
theorem residue_equations_yTranslate
    (a : WeierstrassChart S) (s t x y : S)
    (hs : KaehlerDifferential.D R S s = 0)
    (ht : KaehlerDifferential.D R S t = 0)
    (omega : Ω[S⁄R])
    (hJ : verticalJacobian (yTranslate a s t) x y • omega =
      KaehlerDifferential.D R S x)
    (hG : horizontalJacobian (yTranslate a s t) x y • omega =
      KaehlerDifferential.D R S y) :
    verticalJacobian a x (y + s * x + t) • omega = KaehlerDifferential.D R S x ∧
      horizontalJacobian a x (y + s * x + t) • omega =
        KaehlerDifferential.D R S (y + s * x + t) := by
  constructor
  · rw [verticalJacobian_yTranslate]
    exact hJ
  · rw [horizontalJacobian_yTranslate, add_smul, hG, mul_smul, hJ]
    exact (d_yTranslate s t x y hs ht).symm

/-- The actual x-translation and y-shear compose with no introduced
normalizing scalar. This is the unipotent portion of the full
Weierstrass coordinate-change law required for canonical Hodge descent. -/
theorem residue_equations_twoTranslations
    (a : WeierstrassChart S) (r s t x y : S)
    (hr : KaehlerDifferential.D R S r = 0)
    (hs : KaehlerDifferential.D R S s = 0)
    (ht : KaehlerDifferential.D R S t = 0)
    (omega : Ω[S⁄R])
    (hJ : verticalJacobian (yTranslate (xTranslate a r) s t) x y • omega =
      KaehlerDifferential.D R S x)
    (hG : horizontalJacobian (yTranslate (xTranslate a r) s t) x y • omega =
      KaehlerDifferential.D R S y) :
    verticalJacobian a (x + r) (y + s * x + t) • omega =
      KaehlerDifferential.D R S (x + r) ∧
    horizontalJacobian a (x + r) (y + s * x + t) • omega =
      KaehlerDifferential.D R S (y + s * x + t) := by
  obtain ⟨hJy, hGy⟩ :=
    residue_equations_yTranslate (R := R) (xTranslate a r)
      s t x y hs ht omega hJ hG
  exact residue_equations_xTranslate (R := R) a r x (y + s * x + t)
    hr omega hJy hGy

end ActualKaehlerDifferentials
end ArithCoh.Mumford.WeierstrassChart
