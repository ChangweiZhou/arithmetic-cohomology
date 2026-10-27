import GateACanonicalActionOriginalChartFrames
import GateASourceLineOverlapRestriction
/-! Source draft. The original coefficient chain action restricted canonically
to its SAME actual overlap. No overlap action or group law is supplied. This
is still an Ωw/Kw action, not the original full tempered H action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction
open GateASourceLineNodePullback GateASourceLineNodeRefinement GateASourceLineOverlapSquare
  GateASourceLineOverlapRestriction GateASourceConstTower.Actual
  GateACanonicalActionOriginalChartFrames GateACanonicalActionOriginalChain
  GateACanonicalActionOriginalGroup ActualNativeTateBase
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
local instance originalOverlapOpen (N : ℕ+) (i : ℤ) :
    LocallyRingedSpace.IsOpenImmersion (sourceOverlap D w htwo hw N ⟨i⟩) :=
  GateASourceEtaLevelLine.overlapMap_open ((actualTower D w htwo hw).R N)
    ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
    ((actualTower D w htwo hw).q_mem N) ⟨i⟩

/-- Actual overlap-open invariance is DERIVED from actual node invariance. -/
theorem originalOverlap_preimage (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    (Opens.map (originalChainMap D w htwo hw σ N).base).obj
      (GateASourceEtaLevelLine.overlapOpen ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
        ((actualTower D w htwo hw).q_mem N) ⟨i⟩) =
      GateASourceEtaLevelLine.overlapOpen ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
        ((actualTower D w htwo hw).q_mem N) ⟨i⟩ := by
  rw [GateASourceEtaLevelLine.overlapOpen_eq _ _ _ _
    (show (⟨i+1⟩ : ULift.{u} ℤ).down-(⟨i⟩ : ULift.{u} ℤ).down=1 by simp)]
  change (Opens.map (originalChainMap D w htwo hw σ N).base).obj
    (nodeOpen D w htwo hw N i ⊓ nodeOpen D w htwo hw N (i+1)) = _
  change (Opens.map (originalChainMap D w htwo hw σ N).base).obj (nodeOpen D w htwo hw N i) ⊓
    (Opens.map (originalChainMap D w htwo hw σ N).base).obj (nodeOpen D w htwo hw N (i+1)) = _
  rw [originalNode_preimage, originalNode_preimage]

private theorem overlap_range_stable (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    Set.range (sourceOverlap D w htwo hw N ⟨i⟩ ≫ originalChainMap D w htwo hw σ N).base ⊆
      Set.range (sourceOverlap D w htwo hw N ⟨i⟩).base := by
  rintro _ ⟨a,rfl⟩
  have ha : (sourceOverlap D w htwo hw N ⟨i⟩).base a ∈
      GateASourceEtaLevelLine.overlapOpen ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
        ((actualTower D w htwo hw).q_mem N) ⟨i⟩ := ⟨a,Set.mem_univ _,rfl⟩
  rw [← originalOverlap_preimage D w htwo hw σ N i] at ha
  simpa only [Set.image_univ] using ha

/-- The overlap endomorphism is constructed by the actual open immersion's
universal property, retaining the original chain action. -/
def overlapAction (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    overlapSpace D w htwo hw N ⟶ overlapSpace D w htwo hw N :=
  LocallyRingedSpace.IsOpenImmersion.lift (sourceOverlap D w htwo hw N ⟨i⟩)
    (sourceOverlap D w htwo hw N ⟨i⟩ ≫ originalChainMap D w htwo hw σ N)
    (overlap_range_stable D w htwo hw σ N i)

/-- Exact factorization, not an input square. -/
theorem overlapAction_fac (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    overlapAction D w htwo hw σ N i ≫ sourceOverlap D w htwo hw N ⟨i⟩ =
      sourceOverlap D w htwo hw N ⟨i⟩ ≫ originalChainMap D w htwo hw σ N :=
  LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _

/-- Composition follows from the SAME original chain action by monicity. -/
theorem overlapAction_mul (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    overlapAction D w htwo hw σ N i ≫ overlapAction D w htwo hw τ N i =
      overlapAction D w htwo hw (σ*τ) N i := by
  apply (cancel_mono (sourceOverlap D w htwo hw N ⟨i⟩)).mp
  simp only [Category.assoc, overlapAction_fac]
  rw [← Category.assoc, overlapAction_fac, Category.assoc, originalChainMap_mul]

theorem overlapAction_one (N : ℕ+) (i : ℤ) :
    overlapAction D w htwo hw 1 N i = 𝟙 _ := by
  apply (cancel_mono (sourceOverlap D w htwo hw N ⟨i⟩)).mp
  rw [overlapAction_fac, originalChainMap_one, Category.comp_id, Category.id_comp]

def overlapActionIso (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    overlapSpace D w htwo hw N ≅ overlapSpace D w htwo hw N where
  hom := overlapAction D w htwo hw σ N i
  inv := overlapAction D w htwo hw σ⁻¹ N i
  hom_inv_id := by rw [overlapAction_mul, mul_inv_cancel, overlapAction_one]
  inv_hom_id := by rw [overlapAction_mul, inv_mul_cancel, overlapAction_one]
/-- The canonical restricted map has the actual node restriction square,
proved by the original node immersion's monicity. -/
theorem overlapAction_node_square
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    overlapAction D w htwo hw σ N i ≫
      annulusOverlapChart ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N) =
    annulusOverlapChart ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N) ≫
        originalNodeMap D w htwo hw σ N i := by
  letI : LocallyRingedSpace.IsOpenImmersion (sourceChart D w htwo hw N ⟨i⟩) :=
    GateASourceEtaLevelLine.nodeChart_open ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
      ((actualTower D w htwo hw).q_mem N) ⟨i⟩
  apply (cancel_mono (sourceChart D w htwo hw N ⟨i⟩)).mp
  change (overlapAction D w htwo hw σ N i ≫
    annulusOverlapChart ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)) ≫
        sourceChart D w htwo hw N ⟨i⟩ = _
  calc
    _ = overlapAction D w htwo hw σ N i ≫ sourceOverlap D w htwo hw N ⟨i⟩ := by rfl
    _ = sourceOverlap D w htwo hw N ⟨i⟩ ≫ originalChainMap D w htwo hw σ N :=
      overlapAction_fac D w htwo hw σ N i
    _ = _ := by
      change (annulusOverlapChart ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N) ≫
          sourceChart D w htwo hw N ⟨i⟩) ≫ originalChainMap D w htwo hw σ N = _
      rw [Category.assoc, originalNode_square, ← Category.assoc]

local instance originalNodeAdic (N : ℕ+) :
    IsAdicRing (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)) :=
  annulus_isAdicRing _ _ _ ((actualTower D w htwo hw).I N).fg_of_isNoetherianRing
local instance originalOverlapAdic (N : ℕ+) :
    IsAdicRing (GateARootChainGlue.Jx ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)) :=
  GateASourceEtaLevelLine.overlapAdic _ _ _ ((actualTower D w htwo hw).q_mem N)

/-- The actual original overlap action has the actual original ring restriction
square, derived from its constructed geometric square and Spf/Gamma. -/
theorem overlapAction_sections_square
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    (globalSectionsMap
      (GateARootChainGlue.Jx ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
      (GateARootChainGlue.Jx ((actualTower D w htwo hw).R N)
        ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
      (overlapAction D w htwo hw σ N i)).comp
        (GateARootChainGlue.jx ((actualTower D w htwo hw).R N)
          ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)) =
    (GateARootChainGlue.jx ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)).comp
        (globalSectionsMap
          (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
            ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
          (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
            ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
          (originalNodeMap D w htwo hw σ N i)) :=
  GateACanonicalActionNodeSections.basicOpen_sections_square
    (GateARootChainGlue.J ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
    (overlapX ((actualTower D w htwo hw).R N)
      ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N))
    (originalNodeMap D w htwo hw σ N i) (overlapAction D w htwo hw σ N i)
    (overlapAction_node_square D w htwo hw σ N i)

/-- Actual section naturality on the canonically restricted overlap action.
The square used here is the derived factorization above. -/
theorem overlapAction_invApp_square
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ+) (i : ℤ) :
    PresheafedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw N ⟨i⟩).toHom ⊤ ≫
      (originalChainMap D w htwo hw σ N).c.app
        (op (GateASourceEtaLevelLine.overlapOpen ((actualTower D w htwo hw).R N)
          ((actualTower D w htwo hw).I N) ((actualTower D w htwo hw).q N)
          ((actualTower D w htwo hw).q_mem N) ⟨i⟩)) ≫
      (sourceChain D w htwo hw N).presheaf.map
        (homOfLE (le_of_eq (originalOverlap_preimage D w htwo hw σ N i).symm)).op =
    LocallyRingedSpace.Γ.map (overlapAction D w htwo hw σ N i).op ≫
      PresheafedSpace.IsOpenImmersion.invApp (sourceOverlap D w htwo hw N ⟨i⟩).toHom ⊤ :=
  GateAOpenImmersionSectionKernel.invApp_square
    (sourceOverlap D w htwo hw N ⟨i⟩) (sourceOverlap D w htwo hw N ⟨i⟩)
    (originalChainMap D w htwo hw σ N) (overlapAction D w htwo hw σ N i)
    (overlapAction_fac D w htwo hw σ N i).symm

end Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.originalOverlap_preimage
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction_fac
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction_one
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapActionIso

#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction_invApp_square

#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction_node_square

#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalOverlapRestriction.overlapAction_sections_square
