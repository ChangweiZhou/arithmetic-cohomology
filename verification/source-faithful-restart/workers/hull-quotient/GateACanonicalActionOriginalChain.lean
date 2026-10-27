import GateACanonicalActionOriginalPhase
import GateASourceLineNodePullback
import GateACanonicalActionChain
/-! SOURCE ONLY. Feed the original, rather than native, Galois coefficient
restriction and forced phase into the checked arbitrary-ring chain constructor.
This acts on the actual base chain; original root-cover sheets and line lifts
are not inferred from it. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalChain
open GateASourceConstTower.Actual GateASourceLineNodePullback
  GateACanonicalActionOriginalAdapter GateACanonicalActionOriginalPhase ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- A constructed map on the SAME original glued chain, from the original
absolute-Galois automorphism and its forced integral root-of-unity factor. -/
def originalChainMap (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) :
    sourceChain D w htwo hw N ⟶ sourceChain D w htwo hw N :=
  GateACanonicalActionChain.chainMap ((actualTower D w htwo hw).I N)
    ((actualTower D w htwo hw).q N) ((actualTower D w htwo hw).q_mem N)
    (originalIntegerAction D w htwo hw σ N).toRingHom
    (le_of_eq (originalIntegerAction_ideal D w htwo hw σ N))
    (originalPhase D w htwo hw σ N) (originalPeriod_action D w htwo hw σ N)
end Iut.SourceFaithful.GateACanonicalActionOriginalChain
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChain.originalChainMap
