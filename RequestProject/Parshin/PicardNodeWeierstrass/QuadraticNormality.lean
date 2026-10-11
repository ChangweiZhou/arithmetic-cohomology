import RequestProject.Parshin.PicardNodeWeierstrass.IntegralClosedDescent
import RequestProject.Parshin.PicardNodeWeierstrass.IntegralCoordinatesProducer
import RequestProject.Parshin.PicardNodeWeierstrass.PicardQuadraticField
import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticArithmetic
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Actual Picard quadratic order is integrally closed

The normality theorem is deduced from genuinely integral quadratic elements,
their conjugate-derived integral trace/norm, the squarefree Picard discriminant,
and the checked fraction denominator lemma. No target normality, integral
coordinate, or geometric Scheme hypotheses are introduced as assumptions.

This is an intermediate terminal theorem: the final ring equivalence to
`SeriesNode s` via the already-constructed Weierstrass quotient remains a
separate transport step.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

open PicardInvariantNormalization2
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R]

/-- The genuine quadratic algebra corresponding to the Picard node
`T² - W*T + s` is integrally closed over the full coefficient power-series
ring. Node thickness is unrestricted even when divisible by the residue
characteristic. The only tameness condition here is that 2 is invertible. -/
theorem picard_quadratic_order_integrallyClosed
    (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R)
    (h2 : IsUnit (2:R)) :
    IsIntegrallyClosed (QuadraticAlgebra (PowerSeries R)
      (-(PowerSeries.C s)) PowerSeries.X) := by
  let A := PowerSeries R
  let B := QuadraticAlgebra A (-(PowerSeries.C s)) PowerSeries.X
  let F := QuadraticAlgebra (FractionRing A)
    (-(algebraMap A (FractionRing A) (PowerSeries.C s)))
    (algebraMap A (FractionRing A) PowerSeries.X)
  have hchar : (2:R) ≠ 0 := h2.ne_zero
  letI : Fact (∀ x : FractionRing A, x^2 ≠
      -(algebraMap A (FractionRing A) (PowerSeries.C s)) +
      algebraMap A (FractionRing A) PowerSeries.X*x) :=
    ⟨by intro x; simpa only [map_neg] using picard_quadratic_fraction_no_root s hs hm hchar x⟩
  letI : Field F := inferInstance
  letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  letI : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let f : B →ₐ[A] F :=
    { toFun := fun z => ⟨algebraMap A (FractionRing A) z.re,
        algebraMap A (FractionRing A) z.im⟩
      map_zero' := by apply QuadraticAlgebra.ext <;> simp
      map_one' := by
        apply QuadraticAlgebra.ext
        · change algebraMap A (FractionRing A) 1 = 1; exact map_one _
        · change algebraMap A (FractionRing A) 0 = 0; exact map_zero _
      map_add' := by
        intro x y
        apply QuadraticAlgebra.ext
        · change algebraMap A (FractionRing A) (x.re+y.re) = _; exact map_add _ _ _
        · change algebraMap A (FractionRing A) (x.im+y.im) = _; exact map_add _ _ _
      map_mul' := by
        intro x y
        apply QuadraticAlgebra.ext <;>
          dsimp [F, B] <;>
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
            map_add, map_mul, map_neg]
      commutes' := by
        intro r
        apply QuadraticAlgebra.ext
        · rfl
        · change algebraMap A (FractionRing A) 0 = 0
          exact map_zero _ }
  have hf : Function.Injective f := by
    intro x y h
    apply QuadraticAlgebra.ext
    · exact IsFractionRing.injective A (FractionRing A) (congrArg QuadraticAlgebra.re h)
    · exact IsFractionRing.injective A (FractionRing A) (congrArg QuadraticAlgebra.im h)
  apply integrallyClosed_of_integral_image A B F f hf
  intro z hz
  have h2A : IsUnit (2:A) := by
    simpa only [map_ofNat] using h2.map (PowerSeries.C : R →+* A)
  have hD : Squarefree ((PowerSeries.X:A)^2 - 4*PowerSeries.C s) := by
    simpa only [nodeDiscriminant,map_mul,map_ofNat] using
      nodeDiscriminant_squarefree s hs h2
  obtain ⟨x,y,hx,hy⟩ :=
    squarefree_quadratic_integral_coordinates
      (PowerSeries.X:A) (PowerSeries.C s) h2A hD z hz
  refine ⟨(⟨x,y⟩ : B), ?_⟩
  apply QuadraticAlgebra.ext
  · exact hx
  · exact hy

end ArithCoh.Parshin.PicardNodeWeierstrass
