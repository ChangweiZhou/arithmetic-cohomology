module

public import RequestProject.Mumford.WeierstrassFullCoordinateNormalization
public import RequestProject.Mumford.PlaneSmoothAdjunction
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Original Weierstrass affine curve: intrinsic Hodge differential

This is a *geometric* upgrade of the coefficient and Jacobian algebra in
WeierstrassFullCoordinateNormalization. For an actual Weierstrass
hypersurface A=R[x,y]/(F), we identify its two partial derivatives in
the ACTUAL polynomial and quotient rings, then use the previously
constructed smooth plane residue equivalence on Ω[A/R] to define the
invariant differential

  η = residueEquiv⁻¹(1) ∈ Ω[A/R].

Its defining identities on the original Kähler differentials are

  (2y+a1*x+a3) η = -dx,
  (3x²+2a2*x+a4-a1*y) η = -dy.

The conventional Weierstrass differential is ω=-η, so
J*ω=dx and G*ω=dy.

No inverse of 2, 3, or 1728, no choice of a unit partial derivative,
and no scalar comparison of unrelated determinant lines is used.
Smoothness and regularity of the original hypersurface are explicitly
visible geometric inputs. This builds the affine geometric
differential, not its extension across the point at infinity or its
identification with the proper-curve Hodge cohomology determinant.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open MvPolynomial KaehlerDifferential
open ArithCoh.Mumford.PlaneSmoothResidue
open ArithCoh.Mumford.PlaneSmoothAdjunction

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R]

/-- Actual affine Weierstrass equation in R[x,y]. The indices
0 and 1 refer to x and y, respectively. -/
def affineEquation (a : WeierstrassChart R) : Ambient R :=
  X (0 : Fin 2) ^ 3 +
    C a.a2 * X (0 : Fin 2) ^ 2 +
    C a.a4 * X (0 : Fin 2) + C a.a6 -
    (X (1 : Fin 2) ^ 2 +
      C a.a1 * X (0 : Fin 2) * X (1 : Fin 2) +
      C a.a3 * X (1 : Fin 2))

/-- Partial with respect to y of the NEGATED Weierstrass equation
F = x³ + ... - y² - ... . The negative sign is deliberately explicit:
the project's PlaneSmoothResidue normalizes dx by F_y. -/
theorem affineEquation_pderiv_y (a : WeierstrassChart R) :
    pderiv (1 : Fin 2) (affineEquation a) =
      -(2 * X (1 : Fin 2) +
        C a.a1 * X (0 : Fin 2) + C a.a3) := by
  unfold affineEquation
  simp [pderiv_pow, pderiv_mul, pderiv_C_mul,
    pderiv_X_self, pderiv_X_of_ne
      (show (0 : Fin 2) ≠ (1 : Fin 2) by decide)] <;> ring

/-- Partial with respect to x, again for the NEGATED equation F. -/
theorem affineEquation_pderiv_x (a : WeierstrassChart R) :
    pderiv (0 : Fin 2) (affineEquation a) =
      3 * X (0 : Fin 2) ^ 2 +
        2 * C a.a2 * X (0 : Fin 2) +
        C a.a4 - C a.a1 * X (1 : Fin 2) := by
  unfold affineEquation
  simp [pderiv_pow, pderiv_mul, pderiv_C_mul,
    pderiv_X_self, pderiv_X_of_ne
      (show (1 : Fin 2) ≠ (0 : Fin 2) by decide)] <;> ring

/-- The genuine coordinate ring of the affine curve. -/
abbrev affineRing (a : WeierstrassChart R) :=
  PlaneRing R (affineEquation a)

def affineX (a : WeierstrassChart R) : affineRing a :=
  coordinate R (affineEquation a) 0

def affineY (a : WeierstrassChart R) : affineRing a :=
  coordinate R (affineEquation a) 1

/-- The actual vertical Jacobian of the *negated* equation is -J. -/
theorem affine_partial_y (a : WeierstrassChart R) :
    partialCoordinate R (affineEquation a) 1 =
      -(2 * affineY a +
        (algebraMap R (affineRing a) a.a1) * affineX a +
        algebraMap R (affineRing a) a.a3) := by
  have hC : ∀ r : R, Ideal.Quotient.mk (Ideal.span {affineEquation a}) (C r) =
      algebraMap R (affineRing a) r := fun r => rfl
  change Ideal.Quotient.mk _ (pderiv (1 : Fin 2) (affineEquation a)) = _
  rw [affineEquation_pderiv_y]
  simp [affineX, affineY, coordinate, map_add, map_mul, map_neg,
    map_ofNat, hC]

theorem affine_partial_x (a : WeierstrassChart R) :
    partialCoordinate R (affineEquation a) 0 =
      3 * affineX a ^ 2 +
        2 * (algebraMap R (affineRing a) a.a2) * affineX a +
        algebraMap R (affineRing a) a.a4 -
        (algebraMap R (affineRing a) a.a1) * affineY a := by
  have hC : ∀ r : R, Ideal.Quotient.mk (Ideal.span {affineEquation a}) (C r) =
      algebraMap R (affineRing a) r := fun r => rfl
  change Ideal.Quotient.mk _ (pderiv (0 : Fin 2) (affineEquation a)) = _
  rw [affineEquation_pderiv_x]
  simp [affineX, affineY, coordinate, map_add, map_sub, map_mul, map_pow,
    map_ofNat, hC]

section SmoothAffine

variable (a : WeierstrassChart R)
  [Algebra.FormallySmooth R (affineRing a)]
  (hregular : affineEquation a ∈ nonZeroDivisors (Ambient R))

/-- Actual intrinsic Kähler differential from the existing
geometrically normalized residue isomorphism. This definition works
on the *whole* smooth affine curve, including points where F_y=0. -/
noncomputable def invariantDifferential : Ω[affineRing a⁄R] :=
  (PlaneSmoothAdjunction.residueEquiv R (affineEquation a) hregular).symm 1

/-- The canonical residue of the genuine invariant differential is
exactly 1, without rescaling or choosing a generic basis. -/
theorem invariantDifferential_residue :
    (PlaneSmoothAdjunction.residueEquiv R (affineEquation a) hregular)
      (invariantDifferential a hregular) = 1 := by
  simp [invariantDifferential]

/-- The intrinsic normalized differential is uniquely determined by
the actual residue map on the smooth affine curve. -/
theorem invariantDifferential_unique
    (η : Ω[affineRing a⁄R])
    (hη : (PlaneSmoothAdjunction.residueEquiv R (affineEquation a) hregular) η = 1) :
    η = invariantDifferential a hregular := by
  apply (PlaneSmoothAdjunction.residueEquiv R (affineEquation a) hregular).injective
  rw [hη, invariantDifferential_residue]

/-- Actual differential dx satisfies dx = F_y * η. This is an
identity inside Ω[A/R], not a coordinate identity in an auxiliary line. -/
theorem dx_eq_partial_smul_invariant :
    D R (affineRing a) (affineX a) =
      (partialCoordinate R (affineEquation a) 1) •
        invariantDifferential a hregular := by
  apply (PlaneSmoothAdjunction.residueEquiv R (affineEquation a) hregular).injective
  change residueMap R (affineEquation a)
      (D R (affineRing a) (affineX a)) =
      residueMap R (affineEquation a)
        ((partialCoordinate R (affineEquation a) 1) •
          invariantDifferential a hregular)
  erw [residueMap_du]
  rw [map_smul, smul_eq_mul]
  erw [invariantDifferential_residue]
  ring

/-- Same for dy = -F_x * η, retaining the Koszul/residue sign. -/
theorem dy_eq_partial_smul_invariant :
    D R (affineRing a) (affineY a) =
      -(partialCoordinate R (affineEquation a) 0) •
        invariantDifferential a hregular := by
  apply (PlaneSmoothAdjunction.residueEquiv R (affineEquation a) hregular).injective
  change residueMap R (affineEquation a)
      (D R (affineRing a) (affineY a)) =
      residueMap R (affineEquation a)
        (-(partialCoordinate R (affineEquation a) 0) •
          invariantDifferential a hregular)
  erw [residueMap_dv]
  rw [map_smul, smul_eq_mul]
  erw [invariantDifferential_residue]
  ring

/-- Normalize the sign to the conventional Weierstrass differential
ω=dx/(2y+a₁x+a₃). In our existing plane residue convention
F=x³+...-y²-..., this is -η. It is the actual differential. -/
noncomputable def weierstrassDifferential : Ω[affineRing a⁄R] :=
  -invariantDifferential a hregular

/-- The conventional invariant differential satisfies J*ω = dx. -/
theorem jacobian_smul_weierstrassDifferential :
    (2 * affineY a +
      (algebraMap R (affineRing a) a.a1) * affineX a +
      algebraMap R (affineRing a) a.a3) •
        weierstrassDifferential a hregular =
      D R (affineRing a) (affineX a) := by
  rw [weierstrassDifferential, smul_neg, ← neg_smul,
    ← affine_partial_y]
  exact (dx_eq_partial_smul_invariant a hregular).symm

/-- Likewise (3x²+2a₂x+a₄-a₁y)*ω=dy. This sign is forced
by differentiating the original Weierstrass equation. -/
theorem horizontal_smul_weierstrassDifferential :
    (3 * affineX a ^ 2 +
      2 * (algebraMap R (affineRing a) a.a2) * affineX a +
      algebraMap R (affineRing a) a.a4 -
      (algebraMap R (affineRing a) a.a1) * affineY a) •
        weierstrassDifferential a hregular =
      D R (affineRing a) (affineY a) := by
  rw [weierstrassDifferential, smul_neg]
  have hd := dy_eq_partial_smul_invariant a hregular
  rw [affine_partial_x] at hd
  simpa only [neg_smul] using hd.symm

end SmoothAffine
end ArithCoh.Mumford.WeierstrassChart
