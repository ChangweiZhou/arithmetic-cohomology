import GateACanonicalActionOriginalChartFrames
import GateASourceLineAllLevelTransport
/-! Source draft. Actual local weighted section maps on the SAME original
quadratic-line sheaf. No overlap equality is supplied as an input; the global
map still needs its derived overlap proof. Domain group is original Ωw/Kw,
not the full doubled tempered H. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalTauLocalSheaf
open GateASourceLineNodePullback GateASourceLineNodeRefinement
  GateASourceLineAllLevelTransport GateASourceLineTwistPullback
  GateACanonicalActionOriginalChartFrames GateACanonicalActionOriginalChain
  ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The target open is proved to lie in the SAME original node. -/
theorem actionPreimage_le_node (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+)
    (i : ℤ) (W : Opens (sourceChain D w htwo hw N))
    (hW : W ≤ nodeOpen D w htwo hw N i) :
    sourcePreimage (originalChainMap D w htwo hw σ N) W ≤ nodeOpen D w htwo hw N i := by
  have h := (Opens.map (originalChainMap D w htwo hw σ N).base).monotone hW
  rw [originalNode_preimage D w htwo hw σ N i] at h
  exact h

/-- A real local section map: coefficient in the source frame, pull through
actual f.c, multiply by the actual unit section, reconstruct target frame. -/
def localTauMap (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+)
    (i : ℤ) (W : Opens (sourceChain D w htwo hw N))
    (hW : W ≤ nodeOpen D w htwo hw N i)
    (s : (sourcePowerLine D w htwo hw N 1).val.obj (op W)) :
    (sourcePowerLine D w htwo hw N 1).val.obj
      (op (sourcePreimage (originalChainMap D w htwo hw σ N) W)) := by
  let f := originalChainMap D w htwo hw σ N
  let c := sourceCocycle D w htwo hw N ^ (1 : ℕ)
  let hpre := actionPreimage_le_node D w htwo hw σ N i W hW
  exact (modTwistSectionsEquiv c i hpre).symm
    (TopCat.Presheaf.restrictOpen (F := (sourceChain D w htwo hw N).presheaf)
      (nodeTauFactor D w htwo hw σ N i :
        (sourceChain D w htwo hw N).presheaf.obj (op (nodeOpen D w htwo hw N i)))
      (sourcePreimage f W) hpre *
      sourceSection f (modTwistSectionsEquiv c i hW s))

/-- The constructed local map has the forced original coefficient formula. -/
theorem localTauMap_frame (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+)
    (i : ℤ) (W : Opens (sourceChain D w htwo hw N))
    (hW : W ≤ nodeOpen D w htwo hw N i)
    (s : (sourcePowerLine D w htwo hw N 1).val.obj (op W)) :
    modTwistSectionsEquiv (sourceCocycle D w htwo hw N ^ (1 : ℕ)) i
      (actionPreimage_le_node D w htwo hw σ N i W hW)
      (localTauMap D w htwo hw σ N i W hW s) =
      TopCat.Presheaf.restrictOpen (F := (sourceChain D w htwo hw N).presheaf)
        (nodeTauFactor D w htwo hw σ N i :
          (sourceChain D w htwo hw N).presheaf.obj (op (nodeOpen D w htwo hw N i)))
        (sourcePreimage (originalChainMap D w htwo hw σ N) W)
        (actionPreimage_le_node D w htwo hw σ N i W hW) *
      sourceSection (originalChainMap D w htwo hw σ N)
        (modTwistSectionsEquiv (sourceCocycle D w htwo hw N ^ (1 : ℕ)) i hW s) :=
  LinearEquiv.apply_symm_apply _ _
/-- Restriction naturality is derived on the actual source and target opens;
no local sheaf map or compatibility law is supplied. -/
theorem localTauMap_res (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+)
    (i : ℤ) (W W' : Opens (sourceChain D w htwo hw N))
    (hW : W ≤ nodeOpen D w htwo hw N i) (h : W' ≤ W)
    (s : (sourcePowerLine D w htwo hw N 1).val.obj (op W)) :
    localTauMap D w htwo hw σ N i W' (h.trans hW) (modRes s W' h) =
      modRes (localTauMap D w htwo hw σ N i W hW s)
        (sourcePreimage (originalChainMap D w htwo hw σ N) W')
        ((Opens.map (originalChainMap D w htwo hw σ N).base).monotone h) := by
  apply (modTwistSectionsEquiv (sourceCocycle D w htwo hw N ^ (1 : ℕ)) i
    (actionPreimage_le_node D w htwo hw σ N i W' (h.trans hW))).injective
  rw [localTauMap_frame, modTwistSectionsEquiv_res, localTauMap_frame,
    modTwistSectionsEquiv_res]
  simp only [yres_mul, yres_res, sourceSection_res]

end Iut.SourceFaithful.GateACanonicalActionOriginalTauLocalSheaf
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalTauLocalSheaf.actionPreimage_le_node
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalTauLocalSheaf.localTauMap
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalTauLocalSheaf.localTauMap_frame

#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalTauLocalSheaf.localTauMap_res
