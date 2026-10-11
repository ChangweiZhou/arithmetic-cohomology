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
  let F := QuadraticFracTarget (-(PowerSeries.C s)) PowerSeries.X
  have hchar : (2:R) ≠ 0 := h2.ne_zero
  letI : Field F := picard_quadratic_fraction_field s hs hm hchar
  letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  letI : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let f : B →ₐ[A] F :=
    { toRingHom := quadraticFracRingHom (-(PowerSeries.C s)) PowerSeries.X
      commutes' := by
        intro r
        apply QuadraticAlgebra.ext
        · rfl
        · rfl }
  have hf : Function.Injective f :=
    quadraticFracRingHom_injective (-(PowerSeries.C s)) PowerSeries.X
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
