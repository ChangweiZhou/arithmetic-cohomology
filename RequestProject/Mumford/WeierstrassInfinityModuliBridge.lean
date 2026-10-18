module

public import RequestProject.Mumford.WeierstrassInfinityChart
public import RequestProject.Moduli.WeierstrassFlatCharts
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# CP1: the infinity Kähler chart is the ORIGINAL moduli Y-chart

The earlier infinity differential lived in the actual quotient of
R[x,z] by a Weierstrass polynomial. The existing Moduli flatness
development instead builds a specific polynomial WtildeY over
RUniv[z], with its actual finite-free quotient AdjoinRoot WtildeY.

This file proves that these are the SAME original geometry:

1. Compose the existing finSuccEquiv on R[x,z] with the canonical
   unique-variable equivalence MvPolynomial (Fin 1) R ≃ Polynomial R.
2. Compute the image of the exact original infinity equation.
3. At R=RUniv=Z[a1,a2,a3,a4,a6], it is literally Moduli.WtildeY.
4. Descend the actual algebra equivalence through the two principal
   quotient ideals. In particular the differential construction is
   linked to the previously existing, proved finite-free flat Y-chart.

No new arbitrary family, Picard equality, powered Mumford hypothesis,
or comparison section is introduced. The Z/Y projective-overlap map
and global proper-curve Hodge determinant are still open.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MvPolynomial Polynomial
open ArithCoh.Mumford
open ArithCoh.Mumford.PlaneSmoothResidue
open ArithCoh.Moduli

namespace ArithCoh.Mumford.WeierstrassChart

variable (R : Type*) [CommRing R]

/-- Canonical one-variable equivalence `MvPolynomial (Fin 1) R ≃ Polynomial R`. -/
noncomputable def finOnePolynomialAlgEquiv :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  (MvPolynomial.renameEquiv R (Equiv.equivPUnit.{1, 1} (Fin 1))).trans
    (MvPolynomial.pUnitAlgEquiv R)

@[simp] theorem finOnePolynomialAlgEquiv_X (i : Fin 1) :
    finOnePolynomialAlgEquiv R (X i) = Polynomial.X := by
  simp [finOnePolynomialAlgEquiv]

@[simp] theorem finOnePolynomialAlgEquiv_C (r : R) :
    finOnePolynomialAlgEquiv R (C r) = Polynomial.C r := by
  simp [finOnePolynomialAlgEquiv]

/-- Canonical change of variables R[x,z] ≃ (R[z])[x], composed
from the project's EXISTING finSucc equivalence and Mathlib's
canonical one-variable multivariate-polynomial equivalence. -/
noncomputable def infinityPolynomialEquiv :
    Ambient R ≃ₐ[R] Polynomial (Polynomial R) :=
  (ArithCoh.Mumford.xPoly R).trans
    (Polynomial.mapAlgEquiv (finOnePolynomialAlgEquiv R))

@[simp] theorem infinityPolynomialEquiv_X (i : Fin 2) :
    infinityPolynomialEquiv R (X i) =
      if i = 0 then Polynomial.X else Polynomial.C Polynomial.X := by
  fin_cases i
  · simp [infinityPolynomialEquiv, ArithCoh.Mumford.xPoly_X0]
  · simp [infinityPolynomialEquiv, ArithCoh.Mumford.xPoly_X1]

@[simp] theorem infinityPolynomialEquiv_C (r : R) :
    infinityPolynomialEquiv R (C r) = Polynomial.C (Polynomial.C r) := by
  change (Polynomial.mapAlgEquiv (finOnePolynomialAlgEquiv R))
    ((ArithCoh.Mumford.xPoly R) (C r)) = _
  rw [ArithCoh.Mumford.xPoly_C]
  simp

variable {R}

/-- The canonical closed equation, transported to the original x-over-z
univariate polynomial model. All coefficients remain over R, no division. -/
theorem infinityEquation_infinityPolynomialEquiv (a : WeierstrassChart R) :
    infinityPolynomialEquiv R (infinityEquation a) =
      Polynomial.X ^ 3 +
        Polynomial.C (Polynomial.C a.a2 * Polynomial.X) * Polynomial.X ^ 2 +
        Polynomial.C (-(Polynomial.C a.a1 * Polynomial.X -
          Polynomial.C a.a4 * Polynomial.X ^ 2)) * Polynomial.X +
        Polynomial.C (-(Polynomial.X +
          Polynomial.C a.a3 * Polynomial.X ^ 2 -
          Polynomial.C a.a6 * Polynomial.X ^ 3)) := by
  unfold infinityEquation
  simp only [map_add, map_sub, map_mul, map_pow,
    infinityPolynomialEquiv_X, infinityPolynomialEquiv_C]
  simp only [show (1 : Fin 2) ≠ 0 by decide, if_true, if_false,
    map_add, map_sub, map_mul, map_pow, map_neg]
  ring

/-- Actual universal coefficients, not an arbitrary Deligne datum. -/
def universalInfinityCoefficients : WeierstrassChart RUniv where
  a1 := ArithCoh.Moduli.a₁
  a2 := ArithCoh.Moduli.a₂
  a3 := ArithCoh.Moduli.a₃
  a4 := ArithCoh.Moduli.a₄
  a6 := ArithCoh.Moduli.a₆

/-- This is literally the existing WtildeY polynomial, which the
Moduli branch has independently shown is monic and finite free. -/
theorem infinityEquation_eq_moduli_WtildeY :
    infinityPolynomialEquiv RUniv
      (infinityEquation universalInfinityCoefficients) =
      ArithCoh.Moduli.WtildeY := by
  rw [infinityEquation_infinityPolynomialEquiv]
  unfold universalInfinityCoefficients ArithCoh.Moduli.WtildeY
  simp only [map_add, map_sub, map_mul, map_pow, map_neg]

/-- The actual scheme-chart coordinate rings are isomorphic as
RUniv-algebras. The target is the EXISTING flat/finitely-free
AdjoinRoot realization, not a new sheaf or arbitrary equality of
determinant classes. -/
noncomputable def infinityAffineRingEquivModuli :
    infinityAffineRing universalInfinityCoefficients ≃ₐ[RUniv]
      AdjoinRoot ArithCoh.Moduli.WtildeY := by
  exact Ideal.quotientEquivAlg
    (Ideal.span {infinityEquation universalInfinityCoefficients})
    (Ideal.span {ArithCoh.Moduli.WtildeY})
    (infinityPolynomialEquiv RUniv) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun p => Ideal.span {p}) infinityEquation_eq_moduli_WtildeY.symm)

end ArithCoh.Mumford.WeierstrassChart
