import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionCoordinates

/-!
# Actual quadratic characteristic equation, with no trace/norm premise

Every fraction of a quadratic order obeys a monic quadratic relation
after multiplication by the squared norm denominator. This makes the
input for the forthcoming field trace/norm comparison explicit.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

variable {A : Type*} [CommRing A] [IsDomain A]
    (a b : A)

/-- The concrete quadratic identity in the **two-coordinate ring**.
The order is not assumed normal. -/
theorem quadratic_order_characteristic_identity
    (q : QuadraticAlgebra A a b) :
    q^2 -
      algebraMap A (QuadraticAlgebra A a b) (2*q.re+b*q.im)*q +
      algebraMap A (QuadraticAlgebra A a b) (QuadraticAlgebra.norm q) = 0 := by
  have htr : algebraMap A (QuadraticAlgebra A a b) (2*q.re+b*q.im) =
      q + star q := by
    ext <;> simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] <;> ring
  rw [htr, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  ring

variable [IsDomain (QuadraticAlgebra A a b)]

/-- Every fraction satisfies its explicit norm-denominator-cleared
quadratic polynomial over the original coefficient ring. -/
theorem quadratic_fraction_characteristic_identity
    (z : FractionRing (QuadraticAlgebra A a b)) :
    ∃ t n d : A, d ≠ 0 ∧
      (algebraMap (QuadraticAlgebra A a b)
        (FractionRing (QuadraticAlgebra A a b))
        (algebraMap A (QuadraticAlgebra A a b) d))^2 * z^2 -
      (algebraMap (QuadraticAlgebra A a b)
        (FractionRing (QuadraticAlgebra A a b))
        (algebraMap A (QuadraticAlgebra A a b) d)) *
      (algebraMap (QuadraticAlgebra A a b)
        (FractionRing (QuadraticAlgebra A a b))
        (algebraMap A (QuadraticAlgebra A a b) t)) * z +
      (algebraMap (QuadraticAlgebra A a b)
        (FractionRing (QuadraticAlgebra A a b))
        (algebraMap A (QuadraticAlgebra A a b) n)) = 0 := by
  let Q := QuadraticAlgebra A a b
  let f : Q →+* FractionRing Q := algebraMap Q (FractionRing Q)
  obtain ⟨x, y, d, hd, hz⟩ :=
    quadratic_fraction_denominator_coordinates a b z
  let q : Q := ⟨x,y⟩
  let t : A := 2*x+b*y
  let n : A := QuadraticAlgebra.norm q
  have hq : q^2 - algebraMap A Q t*q + algebraMap A Q n = 0 := by
    exact quadratic_order_characteristic_identity a b q
  have hqF := congrArg f hq
  have hqF' : (f q)^2 - f (algebraMap A Q t)*f q +
      f (algebraMap A Q n) = 0 := by
    simpa only [map_sub, map_add, map_mul, map_pow, map_zero] using hqF
  have hfq : f q = f (algebraMap A Q d) * z := hz.symm
  rw [hfq] at hqF'
  refine ⟨t,n,d,hd,?_⟩
  change (f (algebraMap A Q d))^2*z^2 -
    f (algebraMap A Q d)*f (algebraMap A Q t)*z+
    f (algebraMap A Q n)=0
  convert hqF' using 1 <;> ring

end ArithCoh.Parshin.PicardNodeWeierstrass
