module

public import RequestProject.Mumford.PlaneUnimodularResidue
public import RequestProject.Mumford.PlaneSmoothJacobian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Actual adjunction for a smooth affine plane curve

Formal smoothness of the actual quotient and regularity of its actual equation
derive the Jacobian Bezout identity. The proved residue and principal conormal
maps then supply an actual adjunction equivalence, including its affine tilde
sheaf isomorphism. No derivative-unit, residue-isomorphism or adjunction-map
premise is supplied.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Mumford.PlaneSmoothAdjunction

open PlaneSmoothResidue PlaneResidueNaturality

variable (R : Type*) [CommRing R] (F : Ambient R)
variable [Algebra.FormallySmooth R (PlaneRing R F)]
variable (hF : F ∈ nonZeroDivisors (Ambient R))

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction

include hF in
theorem bezoutGradient : PlaneUnimodularResidue.BezoutGradient R F :=
  PlaneSmoothJacobian.existsJacobianBezout R F hF

/-- The actual smooth quotient's residue is an isomorphism without a selected chart. -/
def residueEquiv : Ω[PlaneRing R F⁄R] ≃ₗ[PlaneRing R F] PlaneRing R F :=
  PlaneUnimodularResidue.residueEquiv R F (bezoutGradient R F hF)

/-- The actual equation and formal smoothness construct the actual affine adjunction. -/
def adjunctionEquiv :
    AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent ≃ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R] :=
  PlaneUnimodularResidue.adjunctionEquiv R F hF (bezoutGradient R F hF)

abbrev AffinePlaneCurve := Spec (CommRingCat.of (PlaneRing R F))

/-- The actual intrinsic affine differential module sheaf. -/
def differentialSheaf : (AffinePlaneCurve R F).Modules :=
  tilde (ModuleCat.of (PlaneRing R F) Ω[PlaneRing R F⁄R])

/-- The actual affine determinant/conormal expression as a module sheaf. -/
def adjunctionSheaf : (AffinePlaneCurve R F).Modules :=
  tilde (ModuleCat.of (PlaneRing R F)
    (AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent))

/-- The actual module equivalence induces the actual affine sheaf isomorphism. -/
def adjunctionSheafIso : adjunctionSheaf R F ≅ differentialSheaf R F :=
  (tilde.functor (CommRingCat.of (PlaneRing R F))).mapIso
    (adjunctionEquiv R F hF).toModuleIso

end ArithCoh.Mumford.PlaneSmoothAdjunction
