module

public import RequestProject.Mumford.PlaneDiagonalConormalDifferentials

/-!
# The actual localized diagonal conormal comparison

The comparison is constructed from the actual map on ideal cotangents along
product localization, followed by scalar extension and the actual Kähler
localization equivalence. Its bijectivity is derived by evaluating on the
proved coordinate frames; the comparison map is not supplied as an input.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open KaehlerDifferential

namespace ArithCoh.Mumford.PlaneDiagonalConormalBaseChange

open PlaneSmoothResidue PlaneDiagonalCoordinates PlaneDiagonalDerivativeChart
open PlaneDiagonalClosedImmersion PlaneDiagonalScheme PlaneDiagonalConormalDifferentials

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : CommSemiring (PlaneRing R F) :=
  (inferInstance : CommRing (PlaneRing R F)).toCommSemiring
local instance : Semiring (PlaneRing R F) :=
  (inferInstance : CommRing (PlaneRing R F)).toSemiring
local instance : Ring (PlaneRing R F) :=
  (inferInstance : CommRing (PlaneRing R F)).toRing
local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction _
local instance : Module (ProductRing R F) (ProductRing R F) := Semiring.toModule
local instance : DistribMulAction (ProductRing R F) (ProductRing R F) :=
  { Monoid.toMulAction (ProductRing R F) with
    smul_zero := fun a => mul_zero a
    smul_add := fun a b c => mul_add a b c }
local instance : MulAction (ProductRing R F) (ProductRing R F) := Monoid.toMulAction _
local instance : Module (ProductNeighborhood R F) (ProductNeighborhood R F) := Semiring.toModule
local instance : DistribMulAction (ProductNeighborhood R F) (ProductNeighborhood R F) :=
  (Semiring.toModule : Module (ProductNeighborhood R F) (ProductNeighborhood R F)).toDistribMulAction
local instance : MulAction (ProductNeighborhood R F) (ProductNeighborhood R F) := Monoid.toMulAction _
local instance : Module (DerivativeChart R F) (DerivativeChart R F) := Semiring.toModule
local instance : DistribMulAction (DerivativeChart R F) (DerivativeChart R F) :=
  (Semiring.toModule : Module (DerivativeChart R F) (DerivativeChart R F)).toDistribMulAction
local instance : MulAction (DerivativeChart R F) (DerivativeChart R F) := Monoid.toMulAction _
local instance : Module (DiagonalQuotient R F) (DiagonalQuotient R F) := Semiring.toModule
local instance : Module (DiagonalQuotient R F) (DiagonalConormal R F) :=
  inferInstanceAs (Module (ProductNeighborhood R F ⧸ DiagonalIdeal R F)
    (DiagonalIdeal R F).Cotangent)
local instance : SMul (DiagonalQuotient R F) (DiagonalConormal R F) :=
  (inferInstance : Module (DiagonalQuotient R F) (DiagonalConormal R F)).toSMul

instance chartConormalModule : Module (DerivativeChart R F) (DiagonalConormal R F) :=
  Module.compHom (DiagonalConormal R F) (quotientDerivativeChart R F).symm.toRingHom

theorem chart_smul_quotient (q : DiagonalQuotient R F) (c : DiagonalConormal R F) :
    quotientDerivativeChart R F q • c = q • c := by
  change ((quotientDerivativeChart R F).symm (quotientDerivativeChart R F q) • c :
    DiagonalConormal R F) = q • c
  rw [(quotientDerivativeChart R F).symm_apply_apply]

theorem coefficientToProductNeighborhood (a : PlaneRing R F) :
    algebraMap (PlaneRing R F) (ProductNeighborhood R F) a =
      algebraMap (ProductRing R F) (ProductNeighborhood R F) (a ⊗ₜ[R] 1) := by
  rw [IsScalarTower.algebraMap_apply (PlaneRing R F) (ProductRing R F) (ProductNeighborhood R F)]
  rfl

theorem quotientDerivativeChart_symm_scalar (a : PlaneRing R F) :
    (quotientDerivativeChart R F).symm (algebraMap (PlaneRing R F) (DerivativeChart R F) a) =
      Ideal.Quotient.mk (DiagonalIdeal R F)
        (algebraMap (ProductRing R F) (ProductNeighborhood R F) (a ⊗ₜ[R] 1)) := by
  apply (quotientDerivativeChart R F).injective
  rw [(quotientDerivativeChart R F).apply_symm_apply, quotientDerivativeChart_mk,
    localizedDiagonal_map, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

theorem chart_algebraMap_smul (a : PlaneRing R F) (c : DiagonalConormal R F) :
    algebraMap (PlaneRing R F) (DerivativeChart R F) a • c = a • c := by
  change (quotientDerivativeChart R F).symm
    (algebraMap (PlaneRing R F) (DerivativeChart R F) a) • c = (a • c : DiagonalConormal R F)
  rw [quotientDerivativeChart_symm_scalar]
  change algebraMap (ProductRing R F) (ProductNeighborhood R F) (a ⊗ₜ[R] 1) • c = a • c
  rw [← coefficientToProductNeighborhood]
  exact IsScalarTower.algebraMap_smul (ProductNeighborhood R F) a c

instance chartConormalScalarTower :
    IsScalarTower (PlaneRing R F) (DerivativeChart R F) (DiagonalConormal R F) :=
  IsScalarTower.of_algebraMap_smul (chart_algebraMap_smul R F)

def productLocalizationA : ProductRing R F →ₐ[PlaneRing R F] ProductNeighborhood R F where
  toRingHom := algebraMap (ProductRing R F) (ProductNeighborhood R F)
  commutes' a := (IsScalarTower.algebraMap_apply (PlaneRing R F) (ProductRing R F)
    (ProductNeighborhood R F) a).symm

theorem productLocalizationA_le_diagonal :
    KaehlerDifferential.ideal R (PlaneRing R F) ≤
      (DiagonalIdeal R F).comap (productLocalizationA R F) :=
  fun _ ht => productLocalization_mem_diagonal R F ht

def globalConormalLocalizationA :
    (KaehlerDifferential.ideal R (PlaneRing R F)).Cotangent →ₗ[PlaneRing R F] DiagonalConormal R F :=
  Ideal.mapCotangent (KaehlerDifferential.ideal R (PlaneRing R F)) (DiagonalIdeal R F)
    (R := PlaneRing R F) (A := ProductRing R F) (B := ProductNeighborhood R F)
    (productLocalizationA R F) (productLocalizationA_le_diagonal R F)

theorem globalConormalLocalizationA_du :
    globalConormalLocalizationA R F (D R (PlaneRing R F) (coordinate R F 0)) =
      coordinateDifferenceClass R F := by
  rw [KaehlerDifferential.D_apply, globalConormalLocalizationA, Ideal.mapCotangent_toCotangent]
  apply congrArg (DiagonalIdeal R F).toCotangent
  apply Subtype.ext
  rfl

def tensorConormalLocalization :
    DerivativeChart R F ⊗[PlaneRing R F] Ω[PlaneRing R F⁄R] →ₗ[DerivativeChart R F]
      DiagonalConormal R F :=
  (globalConormalLocalizationA R F).liftBaseChange (DerivativeChart R F)

def actualChartConormal : Ω[DerivativeChart R F⁄R] →ₗ[DerivativeChart R F] DiagonalConormal R F :=
  (tensorConormalLocalization R F).comp (chartDifferentials R F).symm.toLinearMap

theorem chartDifferentials_du :
    chartDifferentials R F (1 ⊗ₜ[PlaneRing R F] D R (PlaneRing R F) (coordinate R F 0)) =
      D R (DerivativeChart R F) (chartCoordinate R F 0) := by
  simp only [chartDifferentials, tensorKaehlerEquivOfFormallyEtale_apply,
    mapBaseChange_tmul, one_smul, map_D, chartCoordinate]

@[simp] theorem actualChartConormal_du :
    actualChartConormal R F (D R (DerivativeChart R F) (chartCoordinate R F 0)) =
      coordinateDifferenceClass R F := by
  rw [← chartDifferentials_du]
  change tensorConormalLocalization R F ((chartDifferentials R F).symm
    (chartDifferentials R F (1 ⊗ₜ[PlaneRing R F] D R (PlaneRing R F) (coordinate R F 0)))) = _
  rw [(chartDifferentials R F).symm_apply_apply]
  change (1 : DerivativeChart R F) •
    globalConormalLocalizationA R F (D R (PlaneRing R F) (coordinate R F 0)) = _
  rw [globalConormalLocalizationA_du, one_smul]

theorem actualChartConormal_frame (q : DiagonalQuotient R F) :
    actualChartConormal R F (differentialFrame R F q) = diagonalConormalFrame R F q := by
  change actualChartConormal R F
    (quotientDerivativeChart R F q • D R (DerivativeChart R F) (chartCoordinate R F 0)) =
      (q • coordinateDifferenceClass R F : DiagonalConormal R F)
  rw [map_smul, actualChartConormal_du, chart_smul_quotient]

theorem actualChartConormal_bijective : Function.Bijective (actualChartConormal R F) := by
  constructor
  · intro eta eta' h
    obtain ⟨q, rfl⟩ := (differentialFrame R F).surjective eta
    obtain ⟨q', rfl⟩ := (differentialFrame R F).surjective eta'
    rw [actualChartConormal_frame, actualChartConormal_frame] at h
    rw [(diagonalConormalFrame R F).injective h]
  · intro c
    obtain ⟨q, rfl⟩ := (diagonalConormalFrame R F).surjective c
    exact ⟨differentialFrame R F q, actualChartConormal_frame R F q⟩

/-- The actual localized diagonal conormal isomorphism, derived from the actual map. -/
def actualChartConormalEquiv :
    Ω[DerivativeChart R F⁄R] ≃ₗ[DerivativeChart R F] DiagonalConormal R F :=
  LinearEquiv.ofBijective (actualChartConormal R F) (actualChartConormal_bijective R F)

end ArithCoh.Mumford.PlaneDiagonalConormalBaseChange
