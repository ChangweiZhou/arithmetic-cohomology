import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates
import RequestProject.Vasiu.ModuleDualFrames
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Equiv.Basic

/-! The original dual sheaf has an actual point-fibre frame, derived from
the original frame and its evaluation dual. This constructs a comparison
with the linear dual of the original fibre. Evaluation on general original
sections and independence of the local frame are separate subsequent proofs. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p) (hpU : Set.range p ⊆ (U : Set X))
  (s : Γ(F, U)) (hs : IsFrameOn s U)

/-- The scalar frame of the actual original dual-sheaf point pullback. -/
def geometricComplexPointDualFrameCoordinates :
    GeometricComplexPointFibre (dual F) p ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates (dual F) p U pU hp
    (sectionFrameRestrictionUnitIso (dual F) U (dualFrame s hs) (isFrameOn_dualFrame s hs))

/-- A comparison on the actual two point-pullback carriers, with its local
frame still explicit until evaluation preservation proves independence. -/
def geometricComplexPointDualComparisonOfFrame :
    GeometricComplexPointFibre (dual F) p ≃ₗ[ℂ]
      Module.Dual ℂ (GeometricComplexPointFibre F p) :=
  (geometricComplexPointDualFrameCoordinates F p U pU hp s hs).trans
    ((LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm.trans
      (geometricComplexPointFibreCoordinates F p U pU hp
        (sectionFrameRestrictionUnitIso F U s hs)).dualMap)

/-- Literal evaluation is multiplication of the two actual frame coordinates. -/
theorem geometricComplexPointDualComparisonOfFrame_apply
    (f : GeometricComplexPointFibre (dual F) p) (v : GeometricComplexPointFibre F p) :
    geometricComplexPointDualComparisonOfFrame F p U pU hp s hs f v =
      geometricComplexPointFibreCoordinates F p U pU hp
        (sectionFrameRestrictionUnitIso F U s hs) v *
      geometricComplexPointDualFrameCoordinates F p U pU hp s hs f := by
  rfl

/-- The original dual frame evaluates to one on the original frame after
both are sent through the actual point-pullback adjunction units. -/
theorem geometricComplexPointDualComparisonOfFrame_generators :
    geometricComplexPointDualComparisonOfFrame F p U pU hp s hs
      (geometricComplexPointSection (dual F) p U hpU (dualFrame s hs))
      (geometricComplexPointSection F p U hpU s) = 1 := by
  rw [geometricComplexPointDualComparisonOfFrame_apply,
    geometricComplexPointFibreCoordinates_section F p U pU hp hpU s hs]
  change 1 * geometricComplexPointFibreCoordinates (dual F) p U pU hp
    (sectionFrameRestrictionUnitIso (dual F) U (dualFrame s hs) (isFrameOn_dualFrame s hs))
      (geometricComplexPointSection (dual F) p U hpU (dualFrame s hs)) = 1
  rw [geometricComplexPointFibreCoordinates_section (dual F) p U pU hp hpU
    (dualFrame s hs) (isFrameOn_dualFrame s hs), mul_one]

end ArithCoh.RelativeCanonical
