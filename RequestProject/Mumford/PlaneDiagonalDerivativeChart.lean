module

public import RequestProject.Mumford.PlaneDiagonalLocalModel

/-!
# A regular equation for the actual plane diagonal near a smooth point

The localized self-product and its diagonal restriction are constructed from
the actual tensor-product coordinates. Their restriction target is the
principal derivative chart of the curve. The diagonal kernel is principal
and its coordinate difference is regular, by the polynomial cancellation
proved in `PlaneDiagonalCartier`.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneDiagonalDerivativeChart

open PlaneSmoothResidue PlaneDiagonalCartier PlaneDiagonalCoordinates PlaneDiagonalLocalModel

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : CommSemiring (ProductRing R F) :=
  (inferInstance : CommRing (ProductRing R F)).toCommSemiring

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction _

local instance : Module (ProductRing R F) (ProductRing R F) := Semiring.toModule
local instance : DistribMulAction (ProductRing R F) (ProductRing R F) :=
  (Semiring.toModule : Module (ProductRing R F) (ProductRing R F)).toDistribMulAction
local instance : MulAction (ProductRing R F) (ProductRing R F) := Monoid.toMulAction _

local instance : Module (DifferenceRing R F) (DifferenceRing R F) := Semiring.toModule
local instance : DistribMulAction (DifferenceRing R F) (DifferenceRing R F) :=
  (Semiring.toModule : Module (DifferenceRing R F) (DifferenceRing R F)).toDistribMulAction
local instance : MulAction (DifferenceRing R F) (DifferenceRing R F) := Monoid.toMulAction _

def productDenominator : ProductRing R F :=
  (productCoordinates R F).symm
    (quotientDividedDifference (PlaneRing R F) (translatedEquation R F))

@[simp] theorem productDenominator_image :
    productCoordinates R F (productDenominator R F) =
      quotientDividedDifference (PlaneRing R F) (translatedEquation R F) :=
  (productCoordinates R F).apply_symm_apply _

theorem productDenominator_diagonal :
    Algebra.TensorProduct.lmul' R (productDenominator R F) = partialCoordinate R F 1 := by
  rw [← restriction_productCoordinates, productDenominator_image, restriction_dividedDifference]

abbrev ProductNeighborhood := Localization.Away (productDenominator R F)

def localCoordinates : ProductNeighborhood R F ≃+* PlaneNeighborhood R F :=
  IsLocalization.ringEquivOfRingEquiv (ProductNeighborhood R F) (PlaneNeighborhood R F)
    (R := ProductRing R F) (P := DifferenceRing R F)
    (M := Submonoid.powers (productDenominator R F))
    (T := Submonoid.powers (quotientDividedDifference (PlaneRing R F) (translatedEquation R F)))
    (productCoordinates R F).toRingEquiv (by
      have h := Submonoid.map_powers (productCoordinates R F).toRingEquiv.toMonoidHom
        (productDenominator R F)
      rw [h]
      change Submonoid.powers (productCoordinates R F (productDenominator R F)) = _
      rw [productDenominator_image])

@[simp] theorem localCoordinates_map (t : ProductRing R F) :
    localCoordinates R F (algebraMap (ProductRing R F) (ProductNeighborhood R F) t) =
      algebraMap (DifferenceRing R F) (PlaneNeighborhood R F) (productCoordinates R F t) := by
  unfold localCoordinates
  exact IsLocalization.ringEquivOfRingEquiv_eq _ _

def localEquation : ProductNeighborhood R F :=
  algebraMap (ProductRing R F) (ProductNeighborhood R F) (tensorDifference R F 0)

@[simp] theorem localCoordinates_equation :
    localCoordinates R F (localEquation R F) = planeDiagonalEquation R F := by
  rw [localEquation, localCoordinates_map]
  change algebraMap (DifferenceRing R F) (PlaneNeighborhood R F)
    (productToDifference R F (tensorDifference R F 0)) = _
  rw [productToDifference_tensorDifference]
  rfl

@[simp] theorem localCoordinates_symm_equation :
    (localCoordinates R F).symm (planeDiagonalEquation R F) = localEquation R F := by
  apply (localCoordinates R F).injective
  rw [(localCoordinates R F).apply_symm_apply, localCoordinates_equation]

/-- The actual coordinate difference is regular in the localized tensor self-product. -/
theorem localEquation_regular :
    localEquation R F ∈ nonZeroDivisors (ProductNeighborhood R F) := by
  apply mem_nonZeroDivisors_of_injective (f := (localCoordinates R F).toRingHom)
    (localCoordinates R F).injective
  change localCoordinates R F (localEquation R F) ∈ nonZeroDivisors (PlaneNeighborhood R F)
  rw [localCoordinates_equation]
  exact planeDiagonalEquation_regular R F

def derivativeTargetCoordinates :
    DiagonalTarget (PlaneRing R F) (translatedEquation R F) (translatedEquation_origin R F) ≃+*
      DerivativeChart R F :=
  IsLocalization.ringEquivOfRingEquiv
    (DiagonalTarget (PlaneRing R F) (translatedEquation R F) (translatedEquation_origin R F))
    (DerivativeChart R F)
    (R := PlaneRing R F) (P := PlaneRing R F)
    (M := Submonoid.powers (restriction R F
      (quotientDividedDifference (PlaneRing R F) (translatedEquation R F))))
    (T := Submonoid.powers (partialCoordinate R F 1))
    (RingEquiv.refl (PlaneRing R F)) (by
      rw [Submonoid.map_powers]
      change Submonoid.powers (restriction R F
        (quotientDividedDifference (PlaneRing R F) (translatedEquation R F))) = _
      rw [restriction_dividedDifference])

@[simp] theorem derivativeTargetCoordinates_map (a : PlaneRing R F) :
    derivativeTargetCoordinates R F (algebraMap (PlaneRing R F)
      (DiagonalTarget (PlaneRing R F) (translatedEquation R F) (translatedEquation_origin R F)) a) =
      algebraMap (PlaneRing R F) (DerivativeChart R F) a := by
  unfold derivativeTargetCoordinates
  exact IsLocalization.ringEquivOfRingEquiv_eq _ _

/-- The actual restriction of the diagonal to the constructed product neighborhood. -/
def localizedDiagonal : ProductNeighborhood R F →+* DerivativeChart R F :=
  (derivativeTargetCoordinates R F).toRingHom.comp
    ((neighborhoodRestriction (PlaneRing R F) (translatedEquation R F)
      (translatedEquation_origin R F)).comp (localCoordinates R F).toRingHom)

/-- The local map restricts the actual multiplication map on the original tensor product. -/
theorem localizedDiagonal_map (t : ProductRing R F) :
    localizedDiagonal R F (algebraMap (ProductRing R F) (ProductNeighborhood R F) t) =
      algebraMap (PlaneRing R F) (DerivativeChart R F) (Algebra.TensorProduct.lmul' R t) := by
  change derivativeTargetCoordinates R F (neighborhoodRestriction (PlaneRing R F)
    (translatedEquation R F) (translatedEquation_origin R F)
      (localCoordinates R F (algebraMap (ProductRing R F) (ProductNeighborhood R F) t))) = _
  rw [localCoordinates_map, neighborhoodRestriction, IsLocalization.Away.map,
    IsLocalization.map_eq, derivativeTargetCoordinates_map, restriction_productCoordinates]

/-- The actual local diagonal kernel is generated by the proved regular coordinate difference. -/
theorem localizedDiagonal_kernel :
    RingHom.ker (localizedDiagonal R F) = Ideal.span {localEquation R F} := by
  rw [localizedDiagonal,
    RingHom.ker_comp_of_injective (f := (derivativeTargetCoordinates R F).toRingHom) _
      (derivativeTargetCoordinates R F).injective,
    ← RingHom.comap_ker, planeNeighborhood_kernel]
  change (Ideal.span {planeDiagonalEquation R F}).comap
    (localCoordinates R F) = _
  rw [← Ideal.map_symm (localCoordinates R F), Ideal.map_span, Set.image_singleton,
    localCoordinates_symm_equation]

end ArithCoh.Mumford.PlaneDiagonalDerivativeChart
