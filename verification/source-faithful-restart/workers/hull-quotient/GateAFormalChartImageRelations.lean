import GateAChartImageProbe
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
set_option maxHeartbeats 800000
/-- The existing actual gluing image theorem, typed once over the fixed source carrier. -/
theorem pairRange_eq_chartRange (i j : ULift.{u} ℤ) :
    pairRange D w htwo hw i j = chartRange D w htwo hw i ∩ chartRange D w htwo hw j :=
  pairMap_range D w htwo hw i j
/-- The existing actual disjointness theorem, with the same fixed carrier on both images. -/
theorem pairRange_disjoint {i j k : ULift.{u} ℤ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (pairRange D w htwo hw i j) (pairRange D w htwo hw i k) :=
  pairMap_ranges_disjoint D w htwo hw hij hik hjk
end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.pairRange_eq_chartRange
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.pairRange_disjoint
