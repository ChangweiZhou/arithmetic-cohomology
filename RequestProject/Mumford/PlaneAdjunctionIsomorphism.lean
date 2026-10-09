module

public import RequestProject.Mumford.PlaneResidueNaturality
public import RequestProject.Mumford.PrincipalConormalFrame

/-!
# The actual local plane adjunction isomorphism

For a regular defining equation and a unit partial derivative, the actual
adjunction map is an isomorphism. The conormal frame is constructed from
the regular equation, and the differential frame from the actual residue.
This proves bijectivity of the equation-independent map already constructed.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneAdjunctionIsomorphism

open PlaneSmoothResidue PlaneResidueNaturality

variable (R : Type*) [CommRing R] (F : Ambient R)
variable (hF : F ∈ nonZeroDivisors (Ambient R))
variable (hunit : IsUnit (partialCoordinate R F 1))

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction (PlaneRing R F)

/-- The actual adjunction equivalence uses the actual conormal and residue frames. -/
def adjunctionEquiv :
    AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent ≃ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R] :=
  (TensorProduct.congr
    (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F))
    (PrincipalConormalFrame.normalFrame F hF)).trans
    ((TensorProduct.lid (PlaneRing R F) (PlaneRing R F)).trans (residueEquiv hunit).symm)

theorem adjunctionEquiv_tmul (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    adjunctionEquiv R F hF hunit (t ⊗ₜ φ) =
      (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
        φ (equationClass R F)) • (residueEquiv hunit).symm 1 := by
  change (residueEquiv hunit).symm
    (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
      PrincipalConormalFrame.normalFrame F hF φ) = _
  rw [PrincipalConormalFrame.normalFrame_apply]
  have h : PrincipalConormalFrame.equationClass F = equationClass R F := rfl
  rw [h]
  let a := RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
    φ (equationClass R F)
  change (residueEquiv hunit).symm a = a • (residueEquiv hunit).symm 1
  calc
    (residueEquiv hunit).symm a = (residueEquiv hunit).symm (a • (1 : PlaneRing R F)) := by
      rw [smul_eq_mul, mul_one]
    _ = a • (residueEquiv hunit).symm 1 := (residueEquiv hunit).symm.map_smul a 1

/-- The previous genuine map is precisely the underlying map of this equivalence. -/
theorem adjunctionEquiv_eq_equationAdjunction :
    (adjunctionEquiv R F hF hunit).toLinearMap = equationAdjunction R F hunit := by
  apply TensorProduct.ext'
  intro t φ
  rw [LinearEquiv.coe_coe, adjunctionEquiv_tmul, equationAdjunction, frameAdjunction_tmul]

include hF in
theorem equationAdjunction_bijective : Function.Bijective (equationAdjunction R F hunit) := by
  rw [← adjunctionEquiv_eq_equationAdjunction R F hF hunit]
  exact (adjunctionEquiv R F hF hunit).bijective

end ArithCoh.Mumford.PlaneAdjunctionIsomorphism
