module

public import RequestProject.Mumford.WeierstrassDoubleLocalization

/-!
# CP1: the ORIGINAL infinity chart is covered by D(z) and D(G_z)

For the actual Y-chart B=R[x,z]/(G) of a Weierstrass cubic, the
principal open D(z) is the projective overlap with the original
Z-chart. The second open D(G_z) is the previously constructed
derivative neighborhood of infinity, on which the genuine
Kähler differential frame is regular.

To GLUE those frames on the whole Y-chart we must prove that
these opens cover Spec B. This file gives an explicit Bezout
certificate, over an ARBITRARY commutative coefficient ring R:

  z * V + G_z * U = 1    in B,

where V and U are POLYNOMIAL elements computed from the original
Weierstrass coefficients. Neither a smoothness nor a discriminant
condition is necessary for the cover.

Thus Ideal.span {z,G_z} = top in the ORIGINAL B. This is an actual
affine scheme covering condition, not a supplied cover premise,
and uses no moduli/DetCohomology/Mumford comparison axioms.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

open MvPolynomial
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

private abbrev B := infinityAffineRing a

/-- Write the original Y-chart equation as G=x^3+z*H. -/
def infinityEquationH : B a :=
  algebraMap R (B a) a.a2 * infinityX a ^ 2 +
    algebraMap R (B a) a.a4 * infinityX a * infinityZ a +
    algebraMap R (B a) a.a6 * infinityZ a ^ 2 -
    1 - algebraMap R (B a) a.a1 * infinityX a -
    algebraMap R (B a) a.a3 * infinityZ a

/-- Write its actual partial G_z as -(1+a1*x)+z*Q. -/
def infinityDerivativeQ : B a :=
  algebraMap R (B a) a.a2 * infinityX a ^ 2 +
    2 * algebraMap R (B a) a.a4 * infinityX a * infinityZ a +
    3 * algebraMap R (B a) a.a6 * infinityZ a ^ 2 -
    2 * algebraMap R (B a) a.a3 * infinityZ a

/-- Elementary polynomial E=1-t+t^2 for t=a1*x, with
(1+t)*E = 1+t^3 over any commutative ring. -/
def infinityUnitPolynomial : B a :=
  1 - algebraMap R (B a) a.a1 * infinityX a +
    (algebraMap R (B a) a.a1) ^ 2 * infinityX a ^ 2

/-- The original equation has value zero in its ACTUAL quotient. -/
theorem infinityEquation_quotient_zero :
    infinityX a ^ 3 + infinityZ a * infinityEquationH a = 0 := by
  have hG :
      (Ideal.Quotient.mk (Ideal.span {infinityEquation a})
        (infinityEquation a) : B a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
  calc
    infinityX a ^ 3 + infinityZ a * infinityEquationH a =
        Ideal.Quotient.mk (Ideal.span {infinityEquation a})
          (infinityEquation a) := by
            simp [infinityX, infinityZ, infinityEquationH,
              infinityEquation, coordinate, map_add, map_sub,
              map_mul, map_pow, map_one, map_ofNat,
              Ideal.Quotient.algebraMap_eq]
            ring
    _ = 0 := hG

/-- The original Y-chart vertical partial in its actual quotient. -/
theorem infinityPartialZ_eq :
    infinityPartialZ a =
      -(1 + algebraMap R (B a) a.a1 * infinityX a) +
        infinityZ a * infinityDerivativeQ a := by
  unfold infinityPartialZ
  change Ideal.Quotient.mk (Ideal.span {infinityEquation a})
    (pderiv (1 : Fin 2) (infinityEquation a)) = _
  rw [infinityEquation_pderiv_z]
  simp [infinityX, infinityZ, infinityDerivativeQ, coordinate,
    map_add, map_sub, map_mul, map_pow,
    map_neg, map_one, map_ofNat, Ideal.Quotient.algebraMap_eq]
  ring

/-- The intrinsic geometric cover certificate.

  (-G_z)*E + z*(a1^3*H + Q*E) = 1

in the ACTUAL ring R[x,z]/(G), with H,Q,E defined above.
No assumption that the total curve is smooth or reduced. -/
theorem infinity_cover_bezout :
    -(infinityPartialZ a) * infinityUnitPolynomial a +
      infinityZ a *
        ((algebraMap R (B a) a.a1) ^ 3 * infinityEquationH a +
          infinityDerivativeQ a * infinityUnitPolynomial a) = 1 := by
  rw [infinityPartialZ_eq]
  have hpoly :
      -(-(1 + algebraMap R (B a) a.a1 * infinityX a) +
          infinityZ a * infinityDerivativeQ a) * infinityUnitPolynomial a +
        infinityZ a *
          ((algebraMap R (B a) a.a1) ^ 3 * infinityEquationH a +
            infinityDerivativeQ a * infinityUnitPolynomial a) =
        1 + (algebraMap R (B a) a.a1) ^ 3 *
          (infinityX a ^ 3 + infinityZ a * infinityEquationH a) := by
    unfold infinityUnitPolynomial
    ring
  rw [hpoly, infinityEquation_quotient_zero, mul_zero, add_zero]

/-- The ORIGINAL z and G_z generate the unit ideal.
Equivalently D(z) union D(G_z) covers the entire Y-affine chart. -/
theorem infinity_cover_ideal :
    Ideal.span ({infinityZ a, infinityPartialZ a} : Set (B a)) = ⊤ := by
  apply Ideal.eq_top_iff_one.mpr
  apply Ideal.mem_span_pair.mpr
  refine ⟨(algebraMap R (B a) a.a1) ^ 3 * infinityEquationH a +
      infinityDerivativeQ a * infinityUnitPolynomial a,
    -infinityUnitPolynomial a, ?_⟩
  calc
    ((algebraMap R (B a) a.a1) ^ 3 * infinityEquationH a +
        infinityDerivativeQ a * infinityUnitPolynomial a) * infinityZ a +
      -infinityUnitPolynomial a * infinityPartialZ a =
        -(infinityPartialZ a) * infinityUnitPolynomial a +
          infinityZ a *
            ((algebraMap R (B a) a.a1) ^ 3 * infinityEquationH a +
              infinityDerivativeQ a * infinityUnitPolynomial a) := by ring
    _ = 1 := infinity_cover_bezout a

end ArithCoh.Mumford.WeierstrassChart
