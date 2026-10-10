module

public import RequestProject.Mumford.PlaneDiagonalConormalBaseChange

/-!
# Actual factor interchange on the localized diagonal conormal

The action is the scalar extension of the actual tensor-factor interchange
on the original diagonal ideal modulo its square. The actual Kähler
localization map and the actual diagonal conormal comparison transport that
action to the derivative chart. Negation is proved after constructing the
action; it is not the definition of the action.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open KaehlerDifferential TensorProduct

namespace ArithCoh.Mumford.PlaneDiagonalConormalSwap

open PlaneSmoothResidue PlaneDiagonalScheme PlaneDiagonalConormalBaseChange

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

abbrev TensorConormal := DerivativeChart R F ⊗[PlaneRing R F] Ω[PlaneRing R F⁄R]

def tensorFactorSwap : TensorConormal R F →ₗ[DerivativeChart R F] TensorConormal R F :=
  AlgebraTensorModule.lTensor (DerivativeChart R F) (DerivativeChart R F)
    (diagonalCotangentSwapLinear R (PlaneRing R F))

theorem tensorFactorSwap_apply (t : TensorConormal R F) : tensorFactorSwap R F t = -t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => rw [map_add, ht, ht', neg_add]
  | tmul a eta =>
    rw [tensorFactorSwap, AlgebraTensorModule.lTensor_tmul]
    change a ⊗ₜ[PlaneRing R F] diagonalCotangentSwap R (PlaneRing R F) eta = _
    rw [diagonalCotangentSwap_apply, TensorProduct.tmul_neg]

def chartFactorSwap : Ω[DerivativeChart R F⁄R] →ₗ[DerivativeChart R F] Ω[DerivativeChart R F⁄R] :=
  (chartDifferentials R F).toLinearMap.comp
    ((tensorFactorSwap R F).comp (chartDifferentials R F).symm.toLinearMap)

theorem chartFactorSwap_apply (eta : Ω[DerivativeChart R F⁄R]) : chartFactorSwap R F eta = -eta := by
  change chartDifferentials R F (tensorFactorSwap R F ((chartDifferentials R F).symm eta)) = _
  rw [tensorFactorSwap_apply, map_neg, (chartDifferentials R F).apply_symm_apply]

/-- The actual localized conormal action induced by actual factor interchange. -/
def actualConormalSwap : DiagonalConormal R F →ₗ[DerivativeChart R F] DiagonalConormal R F :=
  (actualChartConormalEquiv R F).toLinearMap.comp
    ((chartFactorSwap R F).comp (actualChartConormalEquiv R F).symm.toLinearMap)

/-- The induced actual conormal action is minus the identity over every base ring. -/
theorem actualConormalSwap_apply (c : DiagonalConormal R F) : actualConormalSwap R F c = -c := by
  change actualChartConormalEquiv R F
    (chartFactorSwap R F ((actualChartConormalEquiv R F).symm c)) = _
  rw [chartFactorSwap_apply, map_neg, (actualChartConormalEquiv R F).apply_symm_apply]

theorem actualConormalSwap_eq_neg :
    actualConormalSwap R F = -(LinearMap.id :
      DiagonalConormal R F →ₗ[DerivativeChart R F] DiagonalConormal R F) := by
  apply LinearMap.ext
  intro c
  exact actualConormalSwap_apply R F c

end ArithCoh.Mumford.PlaneDiagonalConormalSwap
