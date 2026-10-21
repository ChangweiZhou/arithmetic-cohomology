import GateAThetaLine
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateANonadjacentNodes
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits GateAThetaLine
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Nonadjacent original integer nodes have literally empty intersection.
This uses the original empty pair overlap, not the weaker empty triple fact. -/
theorem nodeOpen_far (i j : ℤ) (hij : i ≠ j)
    (hf : j-i ≠ 1) (hb : j-i ≠ -1) :
    nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j = ⊥ := by
  let ii : ULift.{u} ℤ := ⟨i⟩
  let jj : ULift.{u} ℤ := ⟨j⟩
  have hne : ii ≠ jj := fun h => hij (congrArg ULift.down h)
  have hr : Set.range ((chainGlue D w htwo hw).f ii jj).base = ∅ := by
    have hleg : Set.range ((chainGlue D w htwo hw).f ii jj).base =
        Set.range (tateF (Integers D w) (maximalIdeal D w)
          (parameter D w htwo hw) ii jj).base := by
      change Set.range (((CategoryTheory.GlueData.ofGlueData'
        (tateChainInvGlueData' (Integers D w) (maximalIdeal D w)
          (parameter D w htwo hw) (parameter_mem D w htwo hw)
          (maximalIdeal_fg D w))).f ii jj)).base = _
      simp only [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f',
        tateChainInvGlueData', dif_neg hne]
      erw [LocallyRingedSpace.range_eqToHom_comp_base]
    rw [hleg]
    rw [tateF_far (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw) hf hb,
      LocallyRingedSpace.range_eqToHom_comp_base, range_emptyTo_empty]
    rfl
  have hp : Set.range (pairMap D w htwo hw ii jj).base = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨a,ha⟩
    have hm : ((chainGlue D w htwo hw).f ii jj).base a ∈
        Set.range ((chainGlue D w htwo hw).f ii jj).base := ⟨a,rfl⟩
    rw [hr] at hm
    exact hm
  have hi := pairMap_range D w htwo hw ii jj
  rw [hp] at hi
  apply SetLike.coe_injective
  change Set.image (rootChart D w htwo hw ii).base Set.univ ∩
    Set.image (rootChart D w htwo hw jj).base Set.univ = ∅
  simpa only [Set.image_univ] using hi.symm
end Iut.SourceFaithful.GateANonadjacentNodes
#print axioms Iut.SourceFaithful.GateANonadjacentNodes.nodeOpen_far
