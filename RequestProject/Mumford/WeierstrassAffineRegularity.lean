module

public import RequestProject.Mumford.WeierstrassAffineKahler
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Regularity of the ORIGINAL affine Weierstrass equation

The preceding intrinsic Kähler-differential construction retained a
separate regular-equation hypothesis. This file derives it from
the original polynomial: F=x³+...-y²-... is monic of degree 3 in x
over R[y], for an ARBITRARY commutative base ring R.

The proof uses the genuine multivariate-to-univariate algebra
equivalence already used by NodeCotangentDefect, not an unproved
geometric smoothness or domain hypothesis. Consequently the actual
smooth-affine differential no longer needs its regularity premise:
only formal smoothness of the original quotient is outstanding.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MvPolynomial Polynomial
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R]

/-- The original Weierstrass polynomial in x with coefficients in R[y].
This is exactly the original affineEquation transported by xPoly. -/
theorem affineEquation_xPoly (a : WeierstrassChart R) :
    ArithCoh.Mumford.xPoly R (affineEquation a) =
      (Polynomial.X ^ 3 +
        (Polynomial.C (MvPolynomial.C a.a2) * Polynomial.X ^ 2 +
          (Polynomial.C
            (MvPolynomial.C a.a4 -
              MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) * Polynomial.X +
            Polynomial.C
              (MvPolynomial.C a.a6 -
                MvPolynomial.X (0 : Fin 1) ^ 2 -
                MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1))))) := by
  unfold affineEquation
  simp only [map_add, map_sub, map_mul, map_pow,
    ArithCoh.Mumford.xPoly_X0,
    ArithCoh.Mumford.xPoly_X1,
    ArithCoh.Mumford.xPoly_C]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

/-- No domain or characteristic assumption: the original equation is
monic as a polynomial in x over R[y]. -/
theorem affineEquation_monic (a : WeierstrassChart R) :
    (ArithCoh.Mumford.xPoly R (affineEquation a)).Monic := by
  rw [affineEquation_xPoly]
  apply Polynomial.monic_X_pow_add
  have h2 : Polynomial.degree
        (Polynomial.C (MvPolynomial.C a.a2) * Polynomial.X ^ 2 :
          Polynomial (MvPolynomial (Fin 1) R)) ≤ 2 :=
    Polynomial.degree_C_mul_X_pow_le 2 _
  have h1 : Polynomial.degree
        (Polynomial.C
          (MvPolynomial.C a.a4 -
            MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) *
              Polynomial.X : Polynomial (MvPolynomial (Fin 1) R)) ≤ 1 :=
    Polynomial.degree_C_mul_X_le _
  have h0 : Polynomial.degree
        (Polynomial.C
          (MvPolynomial.C a.a6 -
            MvPolynomial.X (0 : Fin 1) ^ 2 -
            MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1)) :
              Polynomial (MvPolynomial (Fin 1) R)) ≤ 0 :=
    Polynomial.degree_C_le
  calc
    Polynomial.degree
      (Polynomial.C (MvPolynomial.C a.a2) * Polynomial.X ^ 2 +
        (Polynomial.C
          (MvPolynomial.C a.a4 -
            MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) *
              Polynomial.X +
          Polynomial.C
            (MvPolynomial.C a.a6 -
              MvPolynomial.X (0 : Fin 1) ^ 2 -
              MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1))) :
          Polynomial (MvPolynomial (Fin 1) R))
      ≤ max (Polynomial.degree
          (Polynomial.C (MvPolynomial.C a.a2) * Polynomial.X ^ 2 :
            Polynomial (MvPolynomial (Fin 1) R)))
          (Polynomial.degree
            (Polynomial.C
              (MvPolynomial.C a.a4 -
                MvPolynomial.C a.a1 * MvPolynomial.X (0 : Fin 1)) *
                  Polynomial.X +
              Polynomial.C
                (MvPolynomial.C a.a6 -
                  MvPolynomial.X (0 : Fin 1) ^ 2 -
                  MvPolynomial.C a.a3 * MvPolynomial.X (0 : Fin 1)) :
                Polynomial (MvPolynomial (Fin 1) R))) :=
        Polynomial.degree_add_le _ _
    _ ≤ max 2 (max 1 0) := by
      apply max_le_max h2
      calc
        Polynomial.degree _ ≤ max (Polynomial.degree _) (Polynomial.degree _) :=
          Polynomial.degree_add_le _ _
        _ ≤ max 1 0 := max_le_max h1 h0
    _ < 3 := by decide

/-- The equation is a nonzerodivisor in the actual ambient polynomial
ring, even when the coefficient ring has zero divisors. -/
theorem affineEquation_regular (a : WeierstrassChart R) :
    affineEquation a ∈ nonZeroDivisors (Ambient R) := by
  have hp : IsRegular
      (ArithCoh.Mumford.xPoly R (affineEquation a)) :=
    (affineEquation_monic a).isRegular
  have hF : IsRegular (affineEquation a) := by
    constructor
    · intro p q h
      apply (ArithCoh.Mumford.xPoly R).injective
      apply hp.left
      simpa only [map_mul] using congrArg (ArithCoh.Mumford.xPoly R) h
    · intro p q h
      apply (ArithCoh.Mumford.xPoly R).injective
      apply hp.right
      simpa only [map_mul] using congrArg (ArithCoh.Mumford.xPoly R) h
  exact hF.mem_nonZeroDivisors

section SmoothAffine

variable (a : WeierstrassChart R)
  [Algebra.FormallySmooth R (affineRing a)]

/-- Intrinsic Weierstrass differential in the actual Kähler module,
constructed with no independent regular-equation hypothesis. -/
noncomputable def smoothAffineWeierstrassDifferential : Ω[affineRing a⁄R] :=
  weierstrassDifferential a (affineEquation_regular a)

/-- An actual LINEAR EQUIVALENCE from the original affine coordinate
ring to the original Kähler-differential module. It sends 1 to the
conventional Weierstrass differential. No separate line equivalence
or Hodge-class equality is supplied by the caller. -/
noncomputable def smoothAffineDifferentialFrame :
    affineRing a ≃ₗ[affineRing a] Ω[affineRing a⁄R] :=
  (LinearEquiv.neg (affineRing a)).trans
    (PlaneSmoothAdjunction.residueEquiv R (affineEquation a)
      (affineEquation_regular a)).symm

/-- The distinguished integral frame is exactly the SAME normalized
Kähler element used in the Jacobian identities. -/
theorem smoothAffineDifferentialFrame_one :
    smoothAffineDifferentialFrame a 1 =
      smoothAffineWeierstrassDifferential a := by
  change
    (PlaneSmoothAdjunction.residueEquiv R (affineEquation a)
      (affineEquation_regular a)).symm (-(1 : affineRing a)) =
    -((PlaneSmoothAdjunction.residueEquiv R (affineEquation a)
      (affineEquation_regular a)).symm (1 : affineRing a))
  exact map_neg _ _

/-- In particular the original affine differential module is free
of rank one, without choosing an unrelated basis. -/
theorem smoothAffineDifferentialFrame_bijective :
    Function.Bijective (smoothAffineDifferentialFrame a) :=
  (smoothAffineDifferentialFrame a).bijective

/-- The genuine local Hodge generator satisfies Jω=dx on the entire
formally smooth affine plane curve (not merely on D(J)). -/
theorem jacobian_smul_smoothAffineWeierstrassDifferential :
    (2 * affineY a +
      (algebraMap R (affineRing a) a.a1) * affineX a +
      algebraMap R (affineRing a) a.a3) •
        smoothAffineWeierstrassDifferential a =
      KaehlerDifferential.D R (affineRing a) (affineX a) :=
  jacobian_smul_weierstrassDifferential a (affineEquation_regular a)

/-- The second intrinsic differential relation, with the
geometrically correct positive sign. -/
theorem horizontal_smul_smoothAffineWeierstrassDifferential :
    (3 * affineX a ^ 2 +
      2 * (algebraMap R (affineRing a) a.a2) * affineX a +
      algebraMap R (affineRing a) a.a4 -
      (algebraMap R (affineRing a) a.a1) * affineY a) •
        smoothAffineWeierstrassDifferential a =
      KaehlerDifferential.D R (affineRing a) (affineY a) :=
  horizontal_smul_weierstrassDifferential a (affineEquation_regular a)

end SmoothAffine
end ArithCoh.Mumford.WeierstrassChart
