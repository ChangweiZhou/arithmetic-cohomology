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
section Triple
/-- Pairwise distinct original integer charts have no triple intersection.
This supplies the geometric cocycle simplification without assuming it. -/
theorem triple_node_inter_eq_empty {i j k : ULift.{u} ℤ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (chartRange D w htwo hw i ∩ chartRange D w htwo hw j) ∩
        chartRange D w htwo hw k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨hi,hj⟩,hk⟩
  have hij' : x ∈ pairRange D w htwo hw i j :=
    Eq.mpr (congrArg (fun U : Set (sourceSpace D w htwo hw) => x ∈ U)
      (pairRange_eq_chartRange D w htwo hw i j)) ⟨hi,hj⟩
  have hik' : x ∈ pairRange D w htwo hw i k :=
    Eq.mpr (congrArg (fun U : Set (sourceSpace D w htwo hw) => x ∈ U)
      (pairRange_eq_chartRange D w htwo hw i k)) ⟨hi,hk⟩
  exact Set.disjoint_left.mp (pairRange_disjoint D w htwo hw hij hik hjk) hij' hik'


end Triple
end Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalOverlapUnits.triple_node_inter_eq_empty
