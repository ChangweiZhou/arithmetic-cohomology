import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Quadratic normality: an actual common-denominator fraction coordinate theorem

This is the missing source-to-coordinate step for the squarefree-discriminant
normality proof of the Picard completed node. It is proved for the **entire
fraction field** of the quadratic algebra, not merely the polynomial subring
or the two-coordinate elements already in the quadratic order.

For q in Frac(QuadraticAlgebra A a b), we produce u, v, d in A (d != 0)
with d*q = u + v*omega. The denominator can be chosen as a genuine
quadratic norm of a denominator of q, so no trace, norm, or normality
hypothesis about q is assumed.

This file does NOT assert that the quadratic algebra is integrally closed:
the outstanding step is the integrality of the rational trace/norm of q and
the squarefree-discriminant denominator cancellation.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A : Type*} [CommRing A] [IsDomain A]
    (a b : A) [IsDomain (QuadraticAlgebra A a b)]

/-- A complete fraction-coordinate representation in the *actual* quadratic
algebra, obtained by multiplying by the conjugate of a denominator.

For every fraction `z`, there are three **base-ring** coefficients `x,y,d`
with `d ≠ 0` and
`(d : Frac(Q))*z = ((x,y) : Q)`.
No hypothetical field extension or coordinate map is added. -/
theorem quadratic_fraction_denominator_coordinates
    (z : FractionRing (QuadraticAlgebra A a b)) :
    ∃ x y d : A, d ≠ 0 ∧
      algebraMap (QuadraticAlgebra A a b)
          (FractionRing (QuadraticAlgebra A a b))
          (algebraMap A (QuadraticAlgebra A a b) d) * z =
      algebraMap (QuadraticAlgebra A a b)
        (FractionRing (QuadraticAlgebra A a b))
        (⟨x, y⟩ : QuadraticAlgebra A a b) := by
  let Q := QuadraticAlgebra A a b
  let f : Q →+* FractionRing Q := algebraMap Q (FractionRing Q)
  obtain ⟨u, v, hv, hz⟩ := IsFractionRing.div_surjective (A := Q) z
  let d : A := QuadraticAlgebra.norm v
  have hd : d ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp
      ((QuadraticAlgebra.norm_mem_nonZeroDivisors_iff (z := v)).mpr hv)
  let t : Q := u * star v
  have ht : (⟨t.re, t.im⟩ : Q) = t := by
    cases t
    rfl
  have hdn : algebraMap A Q d = v * star v :=
    QuadraticAlgebra.algebraMap_norm_eq_mul_star v
  have hv0 : v ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have hvF : f v ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective Q (FractionRing Q)).ne hv0
  have hcancel : f v * (f u / f v) = f u := by
    calc
      f v * (f u / f v) = (f v * f u) / f v := (mul_div_assoc _ _ _).symm
      _ = f u := mul_div_cancel_left₀ _ hvF
  refine ⟨t.re, t.im, d, hd, ?_⟩
  change f (algebraMap A Q d) * z = f (⟨t.re, t.im⟩ : Q)
  rw [hdn, ht]
  calc
    f (v * star v) * z = f (v * star v) * (f u / f v) := by
      rw [← hz]
    _ = f (u * star v) := by
      rw [map_mul, map_mul]
      calc
        (f v * f (star v)) * (f u / f v) =
            (f v * (f u / f v)) * f (star v) := by ring
        _ = f u * f (star v) := by rw [hcancel]

end ArithCoh.Parshin.PicardNodeWeierstrass
