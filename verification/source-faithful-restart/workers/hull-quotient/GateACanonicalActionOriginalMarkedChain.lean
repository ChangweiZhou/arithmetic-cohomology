import GateACanonicalActionDeckChainLaws
import GateACanonicalActionOriginalChartFrames
/-! Source draft. Compose the actual geometric deck map with the actual
original coefficient-chain map. This retains the independent geometric delta.
There is NO claim that an arbitrary pair is the original tempered H action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalMarkedChain
open GateASourceConstTower.Actual GateASourceLineNodePullback
  GateACanonicalActionOriginalChartFrames GateACanonicalActionOriginalChain
  GateACanonicalActionOriginalGroup GateACanonicalActionDeckChain
  GateACanonicalActionDeckChainLaws GateANodeDeck ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

def markedChainIso (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+)
    (d : DeckRoot ((actualTower D w htwo hw).R N)) :
    sourceChain D w htwo hw N ≅ sourceChain D w htwo hw N :=
  deckChainIso ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).q_mem N) d ≪≫ originalChainIso D w htwo hw σ N

/-- Actual restriction of the marked map, with BOTH node actions visible. -/
theorem markedChainIso_node (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+)
    (d : DeckRoot ((actualTower D w htwo hw).R N)) (i : ULift.{u} ℤ) :
    sourceChart D w htwo hw N i ≫ (markedChainIso D w htwo hw σ N d).hom =
      (nodeSpf ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N) d ≫
        originalNodeMap D w htwo hw σ N i.down) ≫ sourceChart D w htwo hw N i := by
  change sourceChart D w htwo hw N i ≫
    (deckChainMap ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
      ((actualTower D w htwo hw).q_mem N) d ≫ originalChainMap D w htwo hw σ N) = _
  rw [← Category.assoc, deckChainMap_node, Category.assoc, originalNode_square,
    ← Category.assoc]
end Iut.SourceFaithful.GateACanonicalActionOriginalMarkedChain
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalMarkedChain.markedChainIso
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalMarkedChain.markedChainIso_node
