import GateAFormalTripleIntersection
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000


def overlapIdeal :=
  awayCompletionIdeal
    (annulusIdealOfDefinition (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))
    (overlapX (Integers D w) (maximalIdeal D w) (parameter D w htwo hw))

instance overlapAdic : IsAdicRing (overlapIdeal D w htwo hw) :=
  isAdicRing_awayCompletionIdeal _ _
    (annulusIdealOfDefinition_fg _ _ _ (maximalIdeal_fg D w))


end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.overlapAdic
