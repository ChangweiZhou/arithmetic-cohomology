import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticNormality
import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticAdjoinEquiv
import RequestProject.Parshin.PicardNodeWeierstrass.Completeness

/-!
# Genuine completed Picard node is integrally closed (tame quadratic route)

The only arithmetic hypotheses are an actual complete local principal
domain, nonzero nonunit smoothing parameter, and invertibility of 2.
The proof transports *actual* quadratic-order normality through the already
constructed coordinate change, iterated-series equivalence, degree-two
Weierstrass preparation, and monic quadratic coordinate algebra equivalence.

It does not assume target normality or invoke an abstract conditional
geometry/Arakelov theorem. The global blowup Scheme remains separate.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

open PicardToricIntegration PicardInvariantNormalization2
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]

def actualNodeQuadraticEquiv (s : R) (hs : s ∈ IsLocalRing.maximalIdeal R) :
    SeriesNode s ≃+*
      QuadraticAlgebra (PowerSeries R) (-(PowerSeries.C s)) PowerSeries.X := by
  letI := coefficient_complete
    (Submodule.IsPrincipal.generator (IsLocalRing.maximalIdeal R))
    (Ideal.span_singleton_generator (IsLocalRing.maximalIdeal R)).symm
  let e₁ := (PicardNodeQuadraticCoordinates.node_quadratic_equiv s).toRingEquiv
  let e₂ := quadratic_iterated_equiv s
  let e₃ := (weierstrass_root_equiv s hs).symm
  let e₄ := (twoCoordinateEquiv (PowerSeries.X : PowerSeries R) (PowerSeries.C s)).toRingEquiv
  exact e₁.trans (e₂.trans (e₃.trans e₄))

/-- The actual *constructed* completed nodal quotient
`R[[U,V]]/(UV-s)` is integrally closed at all tame Picard collisions,
for arbitrary positive node thickness. There is no `hNormal` premise. -/
theorem completed_node_integrallyClosed
    (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R)
    (h2 : IsUnit (2:R)) :
    IsIntegrallyClosed (SeriesNode s) := by
  letI : IsIntegrallyClosed
      (QuadraticAlgebra (PowerSeries R) (-(PowerSeries.C s)) PowerSeries.X) :=
    picard_quadratic_order_integrallyClosed s hs hm h2
  exact IsIntegrallyClosed.of_equiv (actualNodeQuadraticEquiv s hm).symm

end ArithCoh.Parshin.PicardNodeWeierstrass
