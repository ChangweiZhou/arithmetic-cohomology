import GateAOriginalForwardSection
import GateAEqualOpenSectionMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalOverlapRestriction
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  ActualQuadraticThetaDivisor
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The original overlap image is a subopen of its original node image. -/
theorem overlap_le_chart (i : ULift.{u} ℤ) :
    overlapOpen D w htwo hw i ≤ chartOpen D w htwo hw i := by
  rintro y ⟨z,hz,rfl⟩
  exact ⟨(annulusOverlapChart (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw)).base z, trivial, rfl⟩

/-- The checked original forward section equation, expressed entirely using
the original nodeSection, overlapLaurentSection and actual overlapOpen. -/
theorem nodeSection_forward (i : ULift.{u} ℤ)
    (p : MvPolynomial (Fin 2) (Integers D w)) :
    overlapLaurentSection D w htwo hw i (forward D w htwo hw p) =
      ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (overlap_le_chart D w htwo hw i)).op).hom
        (nodeSection D w htwo hw i p) :=
  GateAOriginalForwardSection.original_forward_restriction D w htwo hw i p
end Iut.SourceFaithful.GateAOriginalOverlapRestriction
#print axioms Iut.SourceFaithful.GateAOriginalOverlapRestriction.overlap_le_chart
#print axioms Iut.SourceFaithful.GateAOriginalOverlapRestriction.nodeSection_forward
