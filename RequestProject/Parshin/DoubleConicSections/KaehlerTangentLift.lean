import RequestProject.Parshin.DoubleConicSections.KaehlerTangentRoots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Derivation.ToSquareZero

/-!
# Actual first-order algebra homomorphism from the two-step monic tower

This is the reciprocal tangent producer. It does not posit a derivation or
an abstract universal object: it creates a concrete morphism from the
EXISTING AdjoinRoot algebra by its universal property, after checking
the two root equations inside the genuine trivial square-zero ring.

The next theorem must identify the first projection with the identity;
only then may its second component be used as an actual derivation.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections
open Polynomial

variable {R : Type*} [CommRing R]

/-- The original polynomial coefficient algebra is sent to its actual
first-order coordinate z + epsilon*4yu. -/
def tangentBaseMap (a : R) : R[X] →ₐ[R] ChartDual a :=
  Polynomial.aeval (dualZ a)

/-- The first-order chart-algebra homomorphism, obtained by two invocations
of actual AdjoinRoot universal properties rather than a postulated
derivation. -/
def tangentChartHom (a : R) : Chart R a →ₐ[R] ChartDual a := by
  let f := tangentBaseMap a
  letI : Algebra R[X] (ChartDual a) := f.toRingHom.toAlgebra
  have hbaseX : algebraMap R[X] (ChartDual a) X = dualZ a := by
    change f X = dualZ a
    simp [f, tangentBaseMap]
  have hbaseC : algebraMap R[X] (ChartDual a) (C a) =
      TrivSqZeroExt.inl (algebraMap R (Chart R a) a) := by
    change f (C a) = _
    simp [f, tangentBaseMap, TrivSqZeroExt.algebraMap_eq_inl']
  have hU : (dualU a)^2 =
      algebraMap R[X] (ChartDual a) ((1 : R[X])^4 + X^4) := by
    simpa only [map_add, map_pow, map_one, one_pow, hbaseX] using
      dual_u_relation a
  have hY : (dualY a)^2 =
      algebraMap R[X] (ChartDual a) ((1 : R[X])*X) -
        algebraMap R[X] (ChartDual a) (C a)*dualU a := by
    rw [map_mul, map_one, hbaseX, hbaseC, one_mul]
    exact dual_y_relation a
  let F : Chart R a →ₐ[R[X]] ChartDual a :=
    liftCoordinates (C a) (1 : R[X]) X (dualU a) (dualY a) hU hY
  refine { F.toRingHom with commutes' := fun r => ?_ }
  change F (algebraMap R (Chart R a) r) = algebraMap R (ChartDual a) r
  have hbaseR : algebraMap R (Chart R a) r =
      algebraMap R[X] (Chart R a) (C r) := by
    change algebraMap R (Chart R a) r =
      algebraMap R[X] (Chart R a) (algebraMap R R[X] r)
    exact IsScalarTower.algebraMap_apply R R[X] (Chart R a) r
  rw [hbaseR, F.commutes (C r)]
  change f (C r) = algebraMap R (ChartDual a) r
  simp [f, tangentBaseMap]

end ArithCoh.Parshin.DoubleConicSections
