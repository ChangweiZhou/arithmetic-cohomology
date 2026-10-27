import GateACanonicalActionNodeSections
import GateACanonicalActionOriginalGroup
import GateACanonicalActionOriginalLineFactors
import GateASourceLineNodeRefinement
import GateAOpenImmersionSectionKernel
/-! Source draft. Actual chart invariance and actual node-frame sections for
the section-preserving action on the original quadratic line. The inherited
full graded-cover lift is deliberately not identified with this construction. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames
open GateASourceConstTower.Actual GateASourceLineNodePullback
  GateASourceLineNodeRefinement GateACanonicalActionOriginalAdapter
  GateACanonicalActionOriginalPhase GateACanonicalActionOriginalChain
  GateACanonicalActionOriginalGroup GateACanonicalActionOriginalLineFactors
  ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

def originalNodeMap (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    sourceNode D w htwo hw N ⟶ sourceNode D w htwo hw N :=
  GateACanonicalActionNode.formalNodeMap
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).I N)
    (originalIntegerAction D w htwo hw σ N).toRingHom
    (le_of_eq (originalIntegerAction_ideal D w htwo hw σ N))
    ((actualTower D w htwo hw).q N) ((actualTower D w htwo hw).q N)
    ((originalPhase D w htwo hw σ N ^ i : ((actualTower D w htwo hw).R N)ˣ) : _)
    ((originalPhase D w htwo hw σ N ^ (1-i) : ((actualTower D w htwo hw).R N)ˣ) : _)
    (GateACanonicalActionChain.relation ((actualTower D w htwo hw).q N)
      (originalIntegerAction D w htwo hw σ N).toRingHom
      (originalPhase D w htwo hw σ N) (originalPeriod_action D w htwo hw σ N) i)

theorem originalNode_square (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    sourceChart D w htwo hw N ⟨i⟩ ≫ originalChainMap D w htwo hw σ N =
      originalNodeMap D w htwo hw σ N i ≫ sourceChart D w htwo hw N ⟨i⟩ :=
  GateACanonicalActionChain.chainMap_node
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).q_mem N)
    (originalIntegerAction D w htwo hw σ N).toRingHom
    (le_of_eq (originalIntegerAction_ideal D w htwo hw σ N))
    (originalPhase D w htwo hw σ N) (originalPeriod_action D w htwo hw σ N) ⟨i⟩

/-- Exact inverse image of the SAME node open. Both directions follow from
actual original chart squares and the constructed inverse chain map. -/
theorem originalNode_preimage (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    (Opens.map (originalChainMap D w htwo hw σ N).base).obj (nodeOpen D w htwo hw N i) =
      nodeOpen D w htwo hw N i := by
  apply SetLike.coe_injective
  change Set.preimage (originalChainMap D w htwo hw σ N).base
    (nodeOpen D w htwo hw N i : Set _) = (nodeOpen D w htwo hw N i : Set _)
  rw [GateASourceEtaLevelLine.nodeOpen_coe]
  ext x
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨(originalNodeMap D w htwo hw σ⁻¹ N i).base a, ?_⟩
    have hs := congrArg (fun f : sourceNode D w htwo hw N ⟶ sourceChain D w htwo hw N ↦
      f.base a) (originalNode_square D w htwo hw σ⁻¹ N i)
    change (originalChainMap D w htwo hw σ⁻¹ N).base
      ((sourceChart D w htwo hw N ⟨i⟩).base a) = _ at hs
    have hi := congrArg (fun f : sourceChain D w htwo hw N ⟶ sourceChain D w htwo hw N ↦
      f.base x) (originalChainIso D w htwo hw σ N).hom_inv_id
    change (originalChainMap D w htwo hw σ⁻¹ N).base
      ((originalChainMap D w htwo hw σ N).base x) = x at hi
    exact hs.symm.trans ((congrArg (originalChainMap D w htwo hw σ⁻¹ N).base ha).trans hi)
  · rintro ⟨a,rfl⟩
    refine ⟨(originalNodeMap D w htwo hw σ N i).base a, ?_⟩
    exact (congrArg (fun f : sourceNode D w htwo hw N ⟶ sourceChain D w htwo hw N ↦
      f.base a) (originalNode_square D w htwo hw σ N i)).symm

local instance originalChartOpen (N : ℕ+) (i : ℤ) :
    LocallyRingedSpace.IsOpenImmersion (sourceChart D w htwo hw N ⟨i⟩) :=
  GateASourceEtaLevelLine.nodeChart_open ((actualTower D w htwo hw).R N)
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).q_mem N) ⟨i⟩

local instance originalNodeAdic (N : ℕ+) :
    IsAdicRing (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)) :=
  annulus_isAdicRing ((actualTower D w htwo hw).R N)
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).I N).fg_of_isNoetherianRing

/-- Literal coefficient sections on the original node image. This constructs
actual sheaf coefficients, rather than treating scalars as abstract frames. -/
def nodeCoefficient (N : ℕ+) (i : ℤ) :
    (actualTower D w htwo hw).R N →+*
      (sourceChain D w htwo hw N).presheaf.obj (op (nodeOpen D w htwo hw N i)) :=
  (GateAOpenImmersionSectionKernel.sectionRingEquiv
    (sourceChart D w htwo hw N ⟨i⟩) ⊤).toRingHom.comp
      ((globalSectionsEquiv (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))).symm.toRingHom.comp
          (algebraMap ((actualTower D w htwo hw).R N)
            (annulusAlgebra ((actualTower D w htwo hw).R N)
              ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))))

/-- The actual frame multiplier, as a unit of the actual node section ring. -/
def nodeTauFactor (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    ((sourceChain D w htwo hw N).presheaf.obj (op (nodeOpen D w htwo hw N i)))ˣ :=
  Units.map (nodeCoefficient D w htwo hw N i).toMonoidHom
    (tauFrameFactor D w htwo hw σ N i)

/-- Original coefficient naturality, through the SAME actual source node map.
This is the exact ring-coordinate input for the node-chart invApp square. -/
theorem originalNodeMap_sections_constant
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ)
    (c : (actualTower D w htwo hw).R N) :
    globalSectionsMap
      (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
      (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
      (originalNodeMap D w htwo hw σ N i)
      (algebraMap ((actualTower D w htwo hw).R N)
        (annulusAlgebra ((actualTower D w htwo hw).R N)
          ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)) c) =
    algebraMap ((actualTower D w htwo hw).R N)
      (annulusAlgebra ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
      (originalIntegerAction D w htwo hw σ N c) :=
  GateACanonicalActionNodeSections.formalNodeMap_sections_constant
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).I N)
    (originalIntegerAction D w htwo hw σ N).toRingHom
    (le_of_eq (originalIntegerAction_ideal D w htwo hw σ N))
    ((actualTower D w htwo hw).q N) ((actualTower D w htwo hw).q N)
    ((originalPhase D w htwo hw σ N ^ i : ((actualTower D w htwo hw).R N)ˣ) : _)
    ((originalPhase D w htwo hw σ N ^ (1-i) : ((actualTower D w htwo hw).R N)ˣ) : _)
    (GateACanonicalActionChain.relation ((actualTower D w htwo hw).q N)
      (originalIntegerAction D w htwo hw σ N).toRingHom
      (originalPhase D w htwo hw σ N) (originalPeriod_action D w htwo hw σ N) i) c

end Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames.originalNodeMap
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames.originalNode_square
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames.originalNode_preimage

#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames.nodeCoefficient
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames.nodeTauFactor

#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalChartFrames.originalNodeMap_sections_constant
