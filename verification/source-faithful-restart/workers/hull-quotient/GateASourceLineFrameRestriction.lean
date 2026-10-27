import GateASourceLineNodeRefinement

/-! SOURCE ONLY. Actual original overlap-frame scalar maps. These use the
same original base-level morphism and its derived node-cover refinement;
no prescribed Pic marking or source action is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineFrameRestriction
open GateASourceLineNodePullback GateASourceLineNodeRefinement
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

abbrev sections (n : ℕ+) (V : Opens (sourceChain D w htwo hw n)) :=
  (sourceChain D w htwo hw n).presheaf.obj (op V)

/-- The actual coefficient map between original local frames at levels n,m. -/
def nodeFrameMap (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    sections D w htwo hw n (nodeOpen D w htwo hw n i) →+*
      sections D w htwo hw m (nodeOpen D w htwo hw m i) :=
  ((sourceChain D w htwo hw m).presheaf.map
    (homOfLE (node_refines_preimage D w htwo hw n m h i)).op).hom.comp
      ((sourceLevel D w htwo hw n m h).c.app (op (nodeOpen D w htwo hw n i))).hom

/-- The actual same-overlap coefficient map used to compare the pulled-back
n-frame with the k-fold m-frame, where k=m/n remains part of the target. -/
def overlapFrameMap (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ) :
    sections D w htwo hw n (nodeOpen D w htwo hw n i ⊓ nodeOpen D w htwo hw n j) →+*
      sections D w htwo hw m (nodeOpen D w htwo hw m i ⊓ nodeOpen D w htwo hw m j) :=
  ((sourceChain D w htwo hw m).presheaf.map
    (homOfLE (overlap_refines_preimage D w htwo hw n m h i j)).op).hom.comp
      ((sourceLevel D w htwo hw n m h).c.app
        (op (nodeOpen D w htwo hw n i ⊓ nodeOpen D w htwo hw n j))).hom

/-- Local marked generators have coefficient one. This is the canonical
frame map, not an independently selected scalar rescaling. -/
theorem nodeFrameMap_one (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    nodeFrameMap D w htwo hw n m h i 1 = 1 :=
  map_one _

/-- Retaining the original transition is essential: the global tensor-frame
map can be glued only after proving overlapFrameMap sends g_n(i,j) to
(g_m(i,j))^(m/n), using the actual original Laurent power map. No such
transition identity, Pic comparison or source marking is assumed here. -/
def pulledTransition (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ) :=
  let T := GateASourceConstTower.Actual.actualTower D w htwo hw
  overlapFrameMap D w htwo hw n m h i j
    ((GateASourceEtaLevelLine.divisorCocycle (T.R n) (T.I n) (T.q n) (T.q_mem n)).g i j)
end Iut.SourceFaithful.GateASourceLineFrameRestriction
#print axioms Iut.SourceFaithful.GateASourceLineFrameRestriction.nodeFrameMap
#print axioms Iut.SourceFaithful.GateASourceLineFrameRestriction.overlapFrameMap
#print axioms Iut.SourceFaithful.GateASourceLineFrameRestriction.pulledTransition
