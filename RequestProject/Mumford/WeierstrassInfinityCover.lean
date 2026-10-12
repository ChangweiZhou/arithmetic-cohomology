module

public import RequestProject.Mumford.WeierstrassDoubleLocalization
public import Mathlib.RingTheory.Spectrum.Prime.Basic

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

/-- Split the original G_z into -(1+b)+z*Q, where
b=a1*x-a2*x^2 includes the a2 term even at z=0. -/
def infinityUnitSlope : B a :=
  algebraMap R (B a) a.a1 * infinityX a -
    algebraMap R (B a) a.a2 * infinityX a ^ 2

def infinityDerivativeQ : B a :=
  2 * algebraMap R (B a) a.a4 * infinityX a +
    3 * algebraMap R (B a) a.a6 * infinityZ a -
    2 * algebraMap R (B a) a.a3

/-- The universal cubic b^3 is x^3 times this explicit coefficient. -/
def infinityCubicCorrection : B a :=
  (algebraMap R (B a) a.a1 -
    algebraMap R (B a) a.a2 * infinityX a) ^ 3

/-- E=1-b+b^2, so (1+b)*E=1+b^3 over any commutative R. -/
def infinityUnitPolynomial : B a :=
  1 - infinityUnitSlope a + infinityUnitSlope a ^ 2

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

/-- The original Y-chart partial, with its previously omitted a2*x^2
term accounted for in the slope b. -/
theorem infinityPartialZ_eq :
    infinityPartialZ a =
      -(1 + infinityUnitSlope a) +
        infinityZ a * infinityDerivativeQ a := by
  unfold infinityPartialZ
  change Ideal.Quotient.mk (Ideal.span {infinityEquation a})
    (pderiv (1 : Fin 2) (infinityEquation a)) = _
  rw [infinityEquation_pderiv_z]
  simp [infinityX, infinityZ, infinityUnitSlope, infinityDerivativeQ,
    coordinate, map_add, map_sub, map_mul, map_pow,
    map_neg, map_one, map_ofNat, Ideal.Quotient.algebraMap_eq]
  ring

/-- Verified integral polynomial identity in the ORIGINAL quotient:

  (-G_z)*E + z*(C*H+Q*E) = 1,

where b=a1*x-a2*x^2, E=1-b+b^2, C=(a1-a2*x)^3.
This holds even when R has zero divisors and the fiber is singular. -/
theorem infinity_cover_bezout :
    -(infinityPartialZ a) * infinityUnitPolynomial a +
      infinityZ a *
        (infinityCubicCorrection a * infinityEquationH a +
          infinityDerivativeQ a * infinityUnitPolynomial a) = 1 := by
  rw [infinityPartialZ_eq]
  have hpoly :
      -(-(1 + infinityUnitSlope a) +
          infinityZ a * infinityDerivativeQ a) * infinityUnitPolynomial a +
        infinityZ a *
          (infinityCubicCorrection a * infinityEquationH a +
            infinityDerivativeQ a * infinityUnitPolynomial a) =
        1 + infinityCubicCorrection a *
          (infinityX a ^ 3 + infinityZ a * infinityEquationH a) := by
    unfold infinityUnitPolynomial infinityUnitSlope infinityCubicCorrection
    ring
  rw [hpoly, infinityEquation_quotient_zero, mul_zero, add_zero]

/-- The ORIGINAL z and G_z generate the unit ideal.
Equivalently D(z) union D(G_z) covers the entire Y-affine chart. -/
theorem infinity_cover_ideal :
    Ideal.span ({infinityZ a, infinityPartialZ a} : Set (B a)) = ⊤ := by
  apply Ideal.eq_top_iff_one.mpr
  apply Ideal.mem_span_pair.mpr
  refine ⟨infinityCubicCorrection a * infinityEquationH a +
      infinityDerivativeQ a * infinityUnitPolynomial a,
    -infinityUnitPolynomial a, ?_⟩
  calc
    (infinityCubicCorrection a * infinityEquationH a +
        infinityDerivativeQ a * infinityUnitPolynomial a) * infinityZ a +
      -infinityUnitPolynomial a * infinityPartialZ a =
        -(infinityPartialZ a) * infinityUnitPolynomial a +
          infinityZ a *
            (infinityCubicCorrection a * infinityEquationH a +
              infinityDerivativeQ a * infinityUnitPolynomial a) := by ring
    _ = 1 := infinity_cover_bezout a


/-- Every ACTUAL prime of the original Y-chart B lies in D(z) or
D(G_z). This upgrades the polynomial Bezout certificate to the
topological covering condition used in the sheaf gluing step. -/
theorem infinity_prime_in_z_or_derivative_open
    (p : PrimeSpectrum (B a)) :
    infinityZ a ∉ p.asIdeal ∨ infinityPartialZ a ∉ p.asIdeal := by
  by_contra hn
  push_neg at hn
  have hsub : ({infinityZ a, infinityPartialZ a} : Set (B a)) ⊆ p.asIdeal := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hn.1
    · exact hn.2
  have htop : (⊤ : Ideal (B a)) ≤ p.asIdeal := by
    simpa only [← infinity_cover_ideal a] using
      (Ideal.span_le.mpr hsub)
  exact p.isPrime.ne_top (top_unique htop)

/-- Exactly the two principal opens on the genuine affine scheme
cover all its prime-spectrum points. No extra smoothness or
flatness hypothesis enters. -/
theorem infinity_principal_open_cover :
    (PrimeSpectrum.zeroLocus ({infinityZ a} : Set (B a)))ᶜ ∪
      (PrimeSpectrum.zeroLocus ({infinityPartialZ a} : Set (B a)))ᶜ =
        Set.univ := by
  ext p
  rw [Set.mem_union, Set.mem_univ, iff_true]
  simpa only [PrimeSpectrum.mem_compl_zeroLocus_iff_notMem] using
    infinity_prime_in_z_or_derivative_open a p

end ArithCoh.Mumford.WeierstrassChart
