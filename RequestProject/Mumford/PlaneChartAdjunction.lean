module

public import RequestProject.Mumford.PlaneAdjunctionIsomorphism

/-!
# Actual adjunction on the principal derivative chart

The actual localization away from the partial derivative supplies the residue
isomorphism. Extension of the equation-normalized conormal frame supplies its
normal-dual frame. Their tensor with the actual ambient determinant constructs
the local adjunction equivalence without a unit-derivative premise on the
original quotient ring.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneChartAdjunction

open PlaneSmoothResidue PlaneResidueNaturality

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction (PlaneRing R F)
local instance : Module (PlaneRing R F) (DerivativeChart R F) := Algebra.toModule
local instance : Module (DerivativeChart R F) (DerivativeChart R F) := Semiring.toModule
local instance : DistribMulAction (DerivativeChart R F) (DerivativeChart R F) :=
  (Semiring.toModule : Module (DerivativeChart R F) (DerivativeChart R F)).toDistribMulAction
local instance : MulAction (DerivativeChart R F) (DerivativeChart R F) :=
  Monoid.toMulAction (DerivativeChart R F)

abbrev ChartConormal :=
  DerivativeChart R F ⊗[PlaneRing R F] (EquationIdeal R F).Cotangent

abbrev ChartAmbientDeterminant := ⋀[DerivativeChart R F]^2 (ChartForms R F)

def chartEquationClass : ChartConormal R F := 1 ⊗ₜ equationClass R F

variable (hF : F ∈ nonZeroDivisors (Ambient R))

/-- The actual localized conormal frame is extension of the actual principal frame. -/
def conormalFrame : DerivativeChart R F ≃ₗ[DerivativeChart R F] ChartConormal R F :=
  (TensorProduct.AlgebraTensorModule.rid (PlaneRing R F)
    (DerivativeChart R F) (DerivativeChart R F)).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
      (PrincipalConormalFrame.conormalFrame F hF))

@[simp] theorem conormalFrame_one :
    conormalFrame R F hF 1 = chartEquationClass R F := by
  change (1 : DerivativeChart R F) ⊗ₜ[PlaneRing R F]
    PrincipalConormalFrame.conormalFrame F hF 1 = _
  rw [PrincipalConormalFrame.conormalFrame_one]
  rfl

def normalFrame :
    Module.Dual (DerivativeChart R F) (ChartConormal R F) ≃ₗ[DerivativeChart R F]
      DerivativeChart R F :=
  (conormalFrame R F hF).dualMap.trans (LinearMap.ringLmapEquivSelf _ _ _)

@[simp] theorem normalFrame_apply
    (φ : Module.Dual (DerivativeChart R F) (ChartConormal R F)) :
    normalFrame R F hF φ = φ (chartEquationClass R F) := by
  change φ (conormalFrame R F hF 1) = _
  rw [conormalFrame_one]

/-- The actual localized plane adjunction, with no supplied final isomorphism. -/
def adjunctionEquiv :
    ChartAmbientDeterminant R F ⊗[DerivativeChart R F]
      Module.Dual (DerivativeChart R F) (ChartConormal R F) ≃ₗ[DerivativeChart R F]
        Ω[DerivativeChart R F⁄R] :=
  (TensorProduct.congr
    (RelativeCanonical.determinantFrame (chartFormsBasis R F))
    (normalFrame R F hF)).trans
    ((TensorProduct.lid _ _).trans (chartResidueEquiv R F).symm)

theorem adjunctionEquiv_tmul (t : ChartAmbientDeterminant R F)
    (φ : Module.Dual (DerivativeChart R F) (ChartConormal R F)) :
    adjunctionEquiv R F hF (t ⊗ₜ φ) =
      (RelativeCanonical.determinantFrame (chartFormsBasis R F) t *
        φ (chartEquationClass R F)) • (chartResidueEquiv R F).symm 1 := by
  change (chartResidueEquiv R F).symm
    (RelativeCanonical.determinantFrame (chartFormsBasis R F) t * normalFrame R F hF φ) = _
  rw [normalFrame_apply]
  let a := RelativeCanonical.determinantFrame (chartFormsBasis R F) t *
    φ (chartEquationClass R F)
  change (chartResidueEquiv R F).symm a = a • (chartResidueEquiv R F).symm 1
  calc
    (chartResidueEquiv R F).symm a =
        (chartResidueEquiv R F).symm (a • (1 : DerivativeChart R F)) := by
      rw [smul_eq_mul, mul_one]
    _ = a • (chartResidueEquiv R F).symm 1 := (chartResidueEquiv R F).symm.map_smul a 1

end ArithCoh.Mumford.PlaneChartAdjunction
