module

public import RequestProject.Mumford.PlaneDiagonalScheme

/-!
# Concrete conormal and differential generators on the plane diagonal chart

The actual coordinate difference and the actual differential `du` give a
normalized conormal comparison on the derivative chart. Its bijectivity is
proved from the regular diagonal equation and the intrinsic residue
isomorphism, with the actual unit partial derivative. The localization map
on the original diagonal conormal is constructed from the actual product
localization, so factor interchange still acts by negation on its image.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open KaehlerDifferential

namespace ArithCoh.Mumford.PlaneDiagonalConormalDifferentials

open PlaneSmoothResidue PlaneDiagonalCoordinates PlaneDiagonalDerivativeChart
open PlaneDiagonalClosedImmersion PlaneDiagonalScheme

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : CommSemiring (PlaneRing R F) :=
  (inferInstance : CommRing (PlaneRing R F)).toCommSemiring
local instance : Semiring (PlaneRing R F) :=
  (inferInstance : CommRing (PlaneRing R F)).toSemiring
local instance : Ring (PlaneRing R F) :=
  (inferInstance : CommRing (PlaneRing R F)).toRing
local instance : Module (ProductRing R F) (ProductRing R F) := Semiring.toModule
local instance : DistribMulAction (ProductRing R F) (ProductRing R F) :=
  { Monoid.toMulAction (ProductRing R F) with
    smul_zero := fun a => mul_zero a
    smul_add := fun a b c => mul_add a b c }
local instance : MulAction (ProductRing R F) (ProductRing R F) := Monoid.toMulAction _
local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction _
local instance : Module (ProductNeighborhood R F) (ProductNeighborhood R F) := Semiring.toModule
local instance : DistribMulAction (ProductNeighborhood R F) (ProductNeighborhood R F) :=
  (Semiring.toModule : Module (ProductNeighborhood R F) (ProductNeighborhood R F)).toDistribMulAction
local instance : MulAction (ProductNeighborhood R F) (ProductNeighborhood R F) := Monoid.toMulAction _
local instance : Module (DerivativeChart R F) (DerivativeChart R F) := Semiring.toModule
local instance : DistribMulAction (DerivativeChart R F) (DerivativeChart R F) :=
  (Semiring.toModule : Module (DerivativeChart R F) (DerivativeChart R F)).toDistribMulAction
local instance : MulAction (DerivativeChart R F) (DerivativeChart R F) := Monoid.toMulAction _
local instance : Module (DiagonalQuotient R F) (DiagonalQuotient R F) := Semiring.toModule
local instance : DistribMulAction (DiagonalQuotient R F) (DiagonalQuotient R F) :=
  (Semiring.toModule : Module (DiagonalQuotient R F) (DiagonalQuotient R F)).toDistribMulAction
local instance : MulAction (DiagonalQuotient R F) (DiagonalQuotient R F) := Monoid.toMulAction _
local instance : Monoid (DiagonalQuotient R F) :=
  (Ideal.Quotient.commRing (DiagonalIdeal R F)).toMonoid

instance quotientDifferentialModule :
    Module (DiagonalQuotient R F) Ω[DerivativeChart R F⁄R] :=
  Module.compHom Ω[DerivativeChart R F⁄R] (quotientDerivativeChart R F).toRingHom

/-- Multiplication by the actual chart differential of the first coordinate. -/
def differentialGenerator :
    DiagonalQuotient R F →ₗ[DiagonalQuotient R F] Ω[DerivativeChart R F⁄R] where
  toFun q := quotientDerivativeChart R F q • D R (DerivativeChart R F) (chartCoordinate R F 0)
  map_add' a b := by rw [(quotientDerivativeChart R F).map_add a b, add_smul]
  map_smul' a b := by
    change quotientDerivativeChart R F (a * b) • D R (DerivativeChart R F) (chartCoordinate R F 0) =
      quotientDerivativeChart R F a •
        (quotientDerivativeChart R F b • D R (DerivativeChart R F) (chartCoordinate R F 0))
    rw [(quotientDerivativeChart R F).map_mul a b, mul_smul]

theorem differentialGenerator_residue (q : DiagonalQuotient R F) :
    chartResidueMap R F (differentialGenerator R F q) =
      quotientDerivativeChart R F q * chartPartial R F 1 := by
  change chartResidueMap R F
    ((quotientDerivativeChart R F q) • D R (DerivativeChart R F) (chartCoordinate R F 0)) = _
  rw [map_smul, chartResidueMap_du, smul_eq_mul]

theorem differentialGenerator_injective : Function.Injective (differentialGenerator R F) := by
  intro q q' h
  have hr := congrArg (chartResidueMap R F) h
  rw [differentialGenerator_residue, differentialGenerator_residue] at hr
  exact (quotientDerivativeChart R F).injective ((chartPartial_isUnit R F).mul_right_cancel hr)

theorem differentialGenerator_surjective : Function.Surjective (differentialGenerator R F) := by
  obtain ⟨v, hv⟩ := chartPartial_isUnit R F
  intro eta
  refine ⟨(quotientDerivativeChart R F).symm (chartResidueMap R F eta * ↑(v⁻¹)), ?_⟩
  apply chartResidueMap_injective R F
  rw [differentialGenerator_residue, (quotientDerivativeChart R F).apply_symm_apply,
    ← hv, mul_assoc, v.inv_mul, mul_one]

def differentialFrame :
    DiagonalQuotient R F ≃ₗ[DiagonalQuotient R F] Ω[DerivativeChart R F⁄R] :=
  LinearEquiv.ofBijective (differentialGenerator R F)
    ⟨differentialGenerator_injective R F, differentialGenerator_surjective R F⟩

@[simp] theorem differentialFrame_one :
    differentialFrame R F 1 = D R (DerivativeChart R F) (chartCoordinate R F 0) := by
  change quotientDerivativeChart R F 1 • D R (DerivativeChart R F) (chartCoordinate R F 0) = _
  rw [map_one, one_smul]

/-- The concrete coordinate-normalized conormal comparison, with bijectivity derived. -/
def coordinateConormalDifferentials :
    DiagonalConormal R F ≃ₗ[DiagonalQuotient R F] Ω[DerivativeChart R F⁄R] :=
  (diagonalConormalFrame R F).symm.trans (differentialFrame R F)

@[simp] theorem coordinateConormalDifferentials_generator :
    coordinateConormalDifferentials R F (coordinateDifferenceClass R F) =
      D R (DerivativeChart R F) (chartCoordinate R F 0) := by
  rw [← diagonalConormalFrame_one]
  change differentialFrame R F
    ((diagonalConormalFrame R F).symm (diagonalConormalFrame R F 1)) = _
  rw [(diagonalConormalFrame R F).symm_apply_apply, differentialFrame_one]

def productLocalization : ProductRing R F →ₐ[R] ProductNeighborhood R F where
  toRingHom := algebraMap (ProductRing R F) (ProductNeighborhood R F)
  commutes' r := (IsScalarTower.algebraMap_apply R (ProductRing R F) (ProductNeighborhood R F) r).symm

theorem productLocalization_mem_diagonal {t : ProductRing R F}
    (ht : t ∈ KaehlerDifferential.ideal R (PlaneRing R F)) :
    productLocalization R F t ∈ DiagonalIdeal R F := by
  change localizedDiagonal R F
    (algebraMap (ProductRing R F) (ProductNeighborhood R F) t) = 0
  rw [localizedDiagonal_map]
  have hz : Algebra.TensorProduct.lmul' R t = 0 := ht
  rw [hz, map_zero]

theorem productLocalization_le_diagonal :
    KaehlerDifferential.ideal R (PlaneRing R F) ≤
      (DiagonalIdeal R F).comap (productLocalization R F) :=
  fun _ ht => productLocalization_mem_diagonal R F ht

/-- The actual localization map on the original diagonal ideal modulo its square. -/
def globalConormalLocalization :
    (KaehlerDifferential.ideal R (PlaneRing R F)).Cotangent →ₗ[R] DiagonalConormal R F :=
  Ideal.mapCotangent (KaehlerDifferential.ideal R (PlaneRing R F)) (DiagonalIdeal R F)
    (R := R) (A := ProductRing R F) (B := ProductNeighborhood R F)
    (productLocalization R F) (productLocalization_le_diagonal R F)

theorem globalConormalLocalization_du :
    globalConormalLocalization R F (D R (PlaneRing R F) (coordinate R F 0)) =
      coordinateDifferenceClass R F := by
  rw [KaehlerDifferential.D_apply, globalConormalLocalization, Ideal.mapCotangent_toCotangent]
  apply congrArg (DiagonalIdeal R F).toCotangent
  apply Subtype.ext
  rfl

/-- The concrete comparison agrees with actual localization on the coordinate generator. -/
theorem coordinateConormalDifferentials_localized_du :
    coordinateConormalDifferentials R F
      (globalConormalLocalization R F (D R (PlaneRing R F) (coordinate R F 0))) =
      D R (DerivativeChart R F) (chartCoordinate R F 0) := by
  rw [globalConormalLocalization_du, coordinateConormalDifferentials_generator]

/-- Actual factor interchange acts by negation after the actual conormal localization map. -/
theorem globalConormalLocalization_swap (eta : Ω[PlaneRing R F⁄R]) :
    globalConormalLocalization R F (diagonalCotangentSwap R (PlaneRing R F) eta) =
      -globalConormalLocalization R F eta := by
  rw [diagonalCotangentSwap_apply, map_neg]

end ArithCoh.Mumford.PlaneDiagonalConormalDifferentials
