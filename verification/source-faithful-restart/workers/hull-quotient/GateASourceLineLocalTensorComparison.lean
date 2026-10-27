import GateASourceLineTwistPullback
import GateASourceLineNodeRefinement
import GateASourceLineTensorFrame

/-! SOURCE ONLY. The actual local e_n→e_m^(m/n) comparison of constructed
quadratic sheaves on the SAME original node cover. This is not a prescribed
EtTh line marking. Global overlap compatibility still has to be derived. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineLocalTensorComparison
open GateASourceConstTower.Actual GateASourceLineNodePullback
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev originalCocycle (n : ℕ+) :=
  GateASourceEtaLevelLine.divisorCocycle ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)
private abbrev pulledCocycle (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLineTwistPullback.cocycleComap (sourceLevel D w htwo hw n m h)
    (originalCocycle D w htwo hw n)

/-- The actual pulled-back line in the accepted inverse-image twist form. -/
def pulledLine (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    SheafOfModules.{u} (sourceChain D w htwo hw m).ringSheaf :=
  LocallyRingedSpace.modTwist
    (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
    (pulledCocycle D w htwo hw n m h)

/-- The accepted actual pullback isomorphism has this precise target. -/
def actualPullbackIso (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLineTwistPullback.actualPullbackQuadratic D w htwo hw n m h

/-- Canonical actual O-linear source frame on W inside the original m-node.
The domain inclusion is DERIVED from the original tower chart square. -/
def pulledNodeFrame (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ)
    (W : Opens (sourceChain D w htwo hw m))
    (hW : W ≤ GateASourceLineNodeRefinement.nodeOpen D w htwo hw m i) :=
  LocallyRingedSpace.modTwistSectionsEquiv
    (N := SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
    (pulledCocycle D w htwo hw n m h) i
    (hW.trans (GateASourceLineNodeRefinement.node_refines_preimage D w htwo hw n m h i))

/-- The source frame is an actual SHEAF-over-node isomorphism, not a chosen
linear map on a single fibre or an assumed source marking. -/
def pulledNodeFrameIso (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    (pulledLine D w htwo hw n m h).over
      (GateASourceLineNodeRefinement.nodeOpen D w htwo hw m i) ≅
    (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf).over
      (GateASourceLineNodeRefinement.nodeOpen D w htwo hw m i) :=
  GateAThetaLine.overIsoOfLinearEquiv _
    (fun W hW ↦ pulledNodeFrame D w htwo hw n m h i W hW)
    (fun W W' hW h' s ↦ LocallyRingedSpace.modTwistSectionsEquiv_res
      (c := pulledCocycle D w htwo hw n m h) (i := i)
      (hW := hW.trans
        (GateASourceLineNodeRefinement.node_refines_preimage D w htwo hw n m h i)) h' s)

/-- Actual local tensor-frame comparison: source coefficient1 is sent to
coefficient1 of e_m^(m/n). No arbitrary rescaling or quotient cancellation. -/
def localTensorComparison (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    (pulledLine D w htwo hw n m h).over
      (GateASourceLineNodeRefinement.nodeOpen D w htwo hw m i) ≅
    (GateASourceLineTensorFrame.levelTensorTarget D w htwo hw n m).over
      (GateASourceLineNodeRefinement.nodeOpen D w htwo hw m i) :=
  pulledNodeFrameIso D w htwo hw n m h i ≪≫
    (GateASourceLineTensorFrame.tensorNodeFrameIso D w htwo hw m ((m : ℕ)/(n : ℕ)) i).symm
end Iut.SourceFaithful.GateASourceLineLocalTensorComparison
#print axioms Iut.SourceFaithful.GateASourceLineLocalTensorComparison.pulledLine
#print axioms Iut.SourceFaithful.GateASourceLineLocalTensorComparison.actualPullbackIso
#print axioms Iut.SourceFaithful.GateASourceLineLocalTensorComparison.pulledNodeFrameIso
#print axioms Iut.SourceFaithful.GateASourceLineLocalTensorComparison.localTensorComparison
