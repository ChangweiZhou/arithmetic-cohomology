import GateASourceLineActualCocycleCompatibility
import Iut.SourceFaithful.Algebra.RefinementGluingKernel

/-! Global comparison on the actual constructed chain, using the separately
checked sheaf-refinement gluing/inverse theorem and DERIVED actual cocycle equality.
Prescribed original marking and E remain separate obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineActualTensorIso
open GateASourceLineActualCocycleCompatibility

abbrev refinementHom := @Iut.SourceFaithful.RefinementGluingKernel.refinementHom.{u}
abbrev refinementIso := @Iut.SourceFaithful.RefinementGluingKernel.refinementIso.{u}
abbrev refinementHom_unique := @Iut.SourceFaithful.RefinementGluingKernel.refinementHom_unique.{u}
private abbrev refinementIso_frame := @Iut.SourceFaithful.RefinementGluingKernel.refinementIso_frame.{u}

open GateASourceLineNodePullback GateASourceLineNodeRefinement GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev C (n : ℕ+) := GateASourceEtaLevelLine.divisorCocycle
  ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)

private abbrev pulledC (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLineTwistPullback.cocycleComap (sourceLevel D w htwo hw n m h) (C D w htwo hw n)

/-- The normalized actual comparison on the explicit pullback twist. -/
def actualNormalizedTensorIso (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  refinementIso (fun i ↦ node_refines_preimage D w htwo hw n m h i)
    (pulledC D w htwo hw n m h)
    (GateASourceEtaLevelLine.nodeOpen_cover ((T D w htwo hw).R m)
      ((T D w htwo hw).I m) ((T D w htwo hw).q m) ((T D w htwo hw).q_mem m)) ≪≫
    (modTwistFunctorCongr (actualCocycleCompatibility D w htwo hw n m h)).app
      (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)

/-- ORIGINAL CONSTRUCTED tensor-line comparison. Every compatibility input
is derived from the actual original maps; there is no target-shaped premise.
Source Pic/prescribed marking and E remain separate. -/
def actualTensorPullbackIso (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLineTwistPullback.actualPullbackQuadratic D w htwo hw n m h ≪≫
    actualNormalizedTensorIso D w htwo hw n m h

private theorem congrTwist_frame {Y : LocallyRingedSpace.{u}} {V : ℤ → Opens Y}
    {a b : ModCocycle V} (hab : a = b) {W : Opens Y}
    (s : (modTwist (SheafOfModules.unit Y.ringSheaf) a).val.obj (op W)) (i : ℤ) :
    modTwistComp (((modTwistFunctorCongr hab).app
      (SheafOfModules.unit Y.ringSheaf)).hom.val.app (op W) s) i = modTwistComp s i := rfl

/-- The ACTUAL comparison preserves the specified literal local frames.
This is relative frame1 normalization, not an extra absolute source marking. -/
theorem actualNormalizedTensorIso_frame (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (W : Opens (sourceChain D w htwo hw m))
    (s : (modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
      (pulledC D w htwo hw n m h)).val.obj (op W)) (i : ℤ) :
    modTwistComp ((actualNormalizedTensorIso D w htwo hw n m h).hom.val.app (op W) s) i =
      modTwistSectionsEquiv (pulledC D w htwo hw n m h) i
        (inf_le_right.trans (node_refines_preimage D w htwo hw n m h i))
        (modRes s (W ⊓ nodeOpen D w htwo hw m i) inf_le_left) := by
  exact (congrTwist_frame (actualCocycleCompatibility D w htwo hw n m h) _ i).trans
    (refinementIso_frame _ _ _ s i)

/-- Actual fixed-frame uniqueness; its frame property is already supplied
by the constructed actualNormalizedTensorIso, not assumed for its existence. -/
theorem actualNormalizedTensorIso_unique (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (φ : modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
        (pulledC D w htwo hw n m h) ⟶
      modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
        (C D w htwo hw m ^ ((m : ℕ)/(n : ℕ))))
    (hφ : ∀ W (s : (modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
        (pulledC D w htwo hw n m h)).val.obj (op W)) i,
      modTwistComp (φ.val.app (op W) s) i =
        modTwistSectionsEquiv (pulledC D w htwo hw n m h) i
          (inf_le_right.trans (node_refines_preimage D w htwo hw n m h i))
          (modRes s (W ⊓ nodeOpen D w htwo hw m i) inf_le_left)) :
    φ = (actualNormalizedTensorIso D w htwo hw n m h).hom := by
  apply modHom_ext
  intro W s
  apply modTwist_ext
  intro i
  exact (hφ W s i).trans (actualNormalizedTensorIso_frame D w htwo hw n m h W s i).symm

end Iut.SourceFaithful.GateASourceLineActualTensorIso
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.refinementIso
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.refinementHom_unique
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.actualTensorPullbackIso

#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.actualNormalizedTensorIso_frame
#print axioms Iut.SourceFaithful.GateASourceLineActualTensorIso.actualNormalizedTensorIso_unique
