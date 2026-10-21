import GateAFormalOverlapGeometry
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
/-- Literal image set of the original integer chart, with its carrier fixed once. -/
def chartRange (i : ULift.{u} ℤ) : Set (sourceSpace D w htwo hw) :=
  Set.range (rootChart D w htwo hw i).base

/-- Literal image set of the original gluing overlap. -/
def pairRange (i j : ULift.{u} ℤ) : Set (sourceSpace D w htwo hw) :=
  Set.range (pairMap D w htwo hw i j).base


end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
