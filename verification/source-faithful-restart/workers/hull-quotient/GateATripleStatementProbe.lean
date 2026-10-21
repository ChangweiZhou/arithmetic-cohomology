import GateAFormalChartImageRelations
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
def tripleStatement (i j k : ULift.{u} ℤ) : Prop :=
  (chartRange D w htwo hw i ∩ chartRange D w htwo hw j) ∩ chartRange D w htwo hw k = ∅
end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
