module

public import RequestProject.Mumford.PlaneDiagonalDerivativeChart

/-!
# The actual closed immersion on the plane diagonal neighborhood

The constructed diagonal map equals the localization of tensor-product
multiplication. Its actual surjectivity produces a closed immersion of the
derivative chart. The kernel equation and regularity come from the proved
polynomial construction, without a supplied Cartier premise.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneDiagonalClosedImmersion

open PlaneSmoothResidue PlaneDiagonalCoordinates PlaneDiagonalDerivativeChart

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : CommSemiring (ProductRing R F) :=
  (inferInstance : CommRing (ProductRing R F)).toCommSemiring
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

instance productNeighborhoodCommRing : CommRing (ProductNeighborhood R F) :=
  { (inferInstance : CommSemiring (ProductNeighborhood R F)),
    (inferInstance : AddCommGroup (ProductNeighborhood R F)) with }

local instance derivativeTarget_isLocalization :
    IsLocalization.Away ((Algebra.TensorProduct.lmul' R : ProductRing R F →ₐ[R] PlaneRing R F).toRingHom
      (productDenominator R F))
      (DerivativeChart R F) := by
  change IsLocalization.Away (Algebra.TensorProduct.lmul' R (productDenominator R F))
    (DerivativeChart R F)
  rw [productDenominator_diagonal]
  infer_instance

theorem localizedDiagonal_eq_localization :
    localizedDiagonal R F = IsLocalization.Away.map (ProductNeighborhood R F)
      (DerivativeChart R F) (Algebra.TensorProduct.lmul' R).toRingHom (productDenominator R F) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (productDenominator R F))
  apply RingHom.ext
  intro t
  rw [RingHom.comp_apply, RingHom.comp_apply, localizedDiagonal_map, IsLocalization.Away.map]
  exact (IsLocalization.map_eq _ _).symm

/-- The actual localized multiplication is surjective. -/
theorem localizedDiagonal_surjective : Function.Surjective (localizedDiagonal R F) := by
  rw [localizedDiagonal_eq_localization, IsLocalization.Away.map_surjective_iff]
  intro a
  refine ⟨a ⊗ₜ[R] (1 : PlaneRing R F), 0, ?_⟩
  change Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] 1) = _
  simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pow_zero, one_mul]

def localDiagonal : Spec (CommRingCat.of (DerivativeChart R F)) ⟶
    Spec (CommRingCat.of (ProductNeighborhood R F)) :=
  Spec.map (CommRingCat.ofHom (localizedDiagonal R F))

/-- The actual smooth-chart diagonal is a closed immersion. -/
instance localDiagonal_isClosedImmersion : IsClosedImmersion (localDiagonal R F) :=
  IsClosedImmersion.spec_of_surjective _ (localizedDiagonal_surjective R F)

/-- Its actual ring kernel and its actual regular generator, packaged together. -/
theorem localDiagonal_regular_principal :
    RingHom.ker (localizedDiagonal R F) = Ideal.span {localEquation R F} ∧
      localEquation R F ∈ nonZeroDivisors (ProductNeighborhood R F) :=
  ⟨localizedDiagonal_kernel R F, localEquation_regular R F⟩

end ArithCoh.Mumford.PlaneDiagonalClosedImmersion
