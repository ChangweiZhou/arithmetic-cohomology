module

public import RequestProject.Mumford.WeierstrassOverlapKaehler

/-!
# Integral Weierstrass overlap: the forced adjunction sign

On the original projective Z/Y overlap, the actual localization has
`z = yZ`, `w = yZinv`, and `z*w = 1`. The original coordinate change is
`(x_Z,y_Z) = (u*w,w)`. The already constructed genuine Kähler-derivation
lemmas `d_yZinv` and `d_yX_over_yZ` give the Jacobian determinant
`-w^3`. The original defining equations satisfy `G = z^3 F`, so
the equation/conormal scaling from `G` to `F` is `w^3`.

The original affine dualizing generator has residue orientation `-1`,
while the infinity dualizing generator has orientation `+1`.
The resulting normalized determinant/conormal coefficient is EXACTLY
`(-1) * (-w^3) * (w^3)⁻¹ = 1`, without inverting any Jacobian
partial or excluding singular fibres. Its inverse is constructed
from the actual localization, not postulated.

This isolates the actual integral overlap scalar. A global line
isomorphism still needs transport of both original adjunction SHEAVES
over the genuine scheme intersection; this scalar identity alone
is not such an isomorphism or a Mumford section.

Source candidate only; neither Lean compilation nor axiom audit was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

private abbrev overlapDerivation :
    Derivation R (yOverlap a) Ω[yOverlap a⁄R] :=
  KaehlerDifferential.D R (yOverlap a)

/-- The first ROW of the actual coordinate-change Jacobian is obtained by
differentiating `x_Z = u/z` in the ORIGINAL overlap ring, not by declaring
matrix coefficients separately. This uses the checked localization inverse
relation and Kähler Leibniz law. -/
theorem originalOverlap_dx_coefficients :
    overlapDerivation a (yX a * yZinv a) =
      yZinv a • overlapDerivation a (yX a) -
        (yX a * (yZinv a) ^ 2) • overlapDerivation a (yZ a) := by
  rw [d_yX_over_yZ, smul_sub, smul_smul, smul_smul]
  have hcoeff : (yZinv a) ^ 2 * yZ a = yZinv a := by
    calc
      (yZinv a) ^ 2 * yZ a =
        yZinv a * (yZinv a * yZ a) := by ring
      _ = yZinv a := by
        rw [mul_comm (yZinv a) (yZ a), yZ_mul_inv, mul_one]
  rw [hcoeff, mul_comm ((yZinv a) ^ 2) (yX a)]

/-- The second ROW follows by differentiating `y_Z = 1/z` in that SAME
original localized Kähler module. No smoothness of the fibre is used. -/
theorem originalOverlap_dy_coefficients :
    overlapDerivation a (yZinv a) =
      (-(yZinv a) ^ 2) • overlapDerivation a (yZ a) := by
  simpa only [neg_smul] using (d_yZinv a)

/-- The Jacobian determinant of the original coordinate substitution
`(u,z) ↦ (u/z,1/z)`, with coefficients obtained from the previously
proved genuine Kähler derivative formulas. -/
def originalOverlapJacobianScalar : yOverlap a :=
  yZinv a * (-(yZinv a) ^ 2) -
    (-(yX a * (yZinv a) ^ 2)) * 0

theorem originalOverlapJacobianScalar_eq :
    originalOverlapJacobianScalar a = -(yZinv a) ^ 3 := by
  unfold originalOverlapJacobianScalar
  ring

/-- The factor `F = w^3 G` from the ORIGINAL equation comparison.
Unlike a derivative of the defining cubic, this is invertible on
the entire projective overlap, including singular points. -/
def originalOverlapEquationUnit : yOverlap a :=
  (yZinv a) ^ 3

/-- The inverse is the cube of the ORIGINAL other projective coordinate. -/
def originalOverlapEquationUnitInv : yOverlap a :=
  (yZ a) ^ 3

theorem originalOverlapEquationUnit_mul_inv :
    originalOverlapEquationUnit a * originalOverlapEquationUnitInv a = 1 := by
  change (yZinv a) ^ 3 * (yZ a) ^ 3 = 1
  rw [← mul_pow, mul_comm (yZinv a) (yZ a), yZ_mul_inv]
  exact one_pow 3

theorem originalOverlapEquationUnit_inv_mul :
    originalOverlapEquationUnitInv a * originalOverlapEquationUnit a = 1 := by
  rw [mul_comm]
  exact originalOverlapEquationUnit_mul_inv a

/-- The algebraically forced integral dualizing-transition scalar,
including the actual `-1` residue orientation of the affine Z-chart,
the full coordinate-change Jacobian, and the inverse equation factor.
It is *1*, even in the absence of smoothness of the curve. -/
theorem originalOverlapDualizingScalar_eq_one :
    (-1 : yOverlap a) *
        originalOverlapJacobianScalar a *
        originalOverlapEquationUnitInv a = 1 := by
  rw [originalOverlapJacobianScalar_eq]
  change (-1 : yOverlap a) * (-(yZinv a) ^ 3) * (yZ a) ^ 3 = 1
  calc
    (-1 : yOverlap a) * (-(yZinv a) ^ 3) * (yZ a) ^ 3 =
        originalOverlapEquationUnit a * originalOverlapEquationUnitInv a := by
      simp only [originalOverlapEquationUnit, originalOverlapEquationUnitInv]
      ring
    _ = 1 := originalOverlapEquationUnit_mul_inv a

end ArithCoh.Mumford.WeierstrassChart
