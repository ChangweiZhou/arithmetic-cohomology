import GateASourceLineInvAppNaturality
import GateASourceLineNodeRefinement
import GateASourceLineTwistPullback

/-! SOURCE ONLY. Immediate actual pulled-cocycle instantiation; compatibility
is a proof target here, never an input to a claimed original-source result. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
namespace Iut.SourceFaithful.GateASourceLineActualForwardCompatibility
open GateASourceLineNodePullback GateASourceLineNodeRefinement
  GateASourceLineOverlapSquare GateASourceLineInvAppNaturality GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev C (n : ℕ+) := GateASourceEtaLevelLine.divisorCocycle
  ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)

/-- Literal actual pulled transition on the original m-node intersection. -/
def pulledTransitionOnOverlap (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ) :=
  ((sourceChain D w htwo hw m).presheaf.map
    (homOfLE (overlap_refines_preimage D w htwo hw n m h i j)).op).hom
    ((GateASourceLineTwistPullback.cocycleComap (sourceLevel D w htwo hw n m h)
      (C D w htwo hw n)).g i j)

/-- Actual forward overlap equality: source pullback scalar equals the
m-level tensor scalar, retaining k=m/n and the original T orientation. -/
theorem actualForwardCompatibility (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    pulledTransitionOnOverlap D w htwo hw n m h i (i+1) =
      ((C D w htwo hw m).g i (i+1)) ^ ((m : ℕ)/(n : ℕ)) := by
  have hp := originalDirect_quadraticTransition D w htwo hw n m h ⟨i⟩
  convert! hp using 1 <;>
    simp [pulledTransitionOnOverlap, GateASourceLineTwistPullback.cocycleComap,
      GateASourceLineTwistPullback.sourceSection, originalDirectSectionMap,
      imageTop, sourceOverlap, C, GateASourceEtaLevelLine.divisorCocycle,
      GateASourceEtaLevelLine.transition, GateASourceEtaLevelLine.positiveTransition,
      GateASourceEtaLevelLine.intersectionTransition, GateASourceEtaLevelLine.overlapOpen_eq,
      GateASourceLineNodeRefinement.nodeOpen]
end Iut.SourceFaithful.GateASourceLineActualForwardCompatibility
#print axioms Iut.SourceFaithful.GateASourceLineActualForwardCompatibility.actualForwardCompatibility
