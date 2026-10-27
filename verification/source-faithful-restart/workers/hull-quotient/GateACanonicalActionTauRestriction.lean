import GateASourceEtaLevelLine
import GateAOpenImmersionSectionKernel
/-! Source draft: actual node-to-overlap restriction squares used for the
weighted quadratic-line action. Both legs are the original inversion charts;
no overlap compatibility or sheaf action is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum Opposite TopologicalSpace
universe u
namespace Iut.SourceFaithful.GateACanonicalActionTauRestriction
open GateASourceEtaLevelLine GateARootChainToChain
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hq : q ∈ I)
local instance chartOpen (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (nodeChart R I q hq i) :=
  nodeChart_open R I q hq i
local instance overlapOpenInst (i : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (overlapMap R I q hq i) :=
  GateASourceEtaLevelLine.overlapMap_open R I q hq i

/-- The actual overlap image lies in the left node image. -/
theorem overlap_le_left (i : ℤ) :
    overlapOpen R I q hq ⟨i⟩ ≤ nodeOpen R I q hq i := by
  intro x hx
  change x ∈ Set.image (overlapMap R I q hq ⟨i⟩).base Set.univ at hx
  obtain ⟨a,_,rfl⟩ := hx
  change (nodeChart R I q hq ⟨i⟩).base ((annulusOverlapChart R I q).base a) ∈
    Set.image (nodeChart R I q hq ⟨i⟩).base Set.univ
  exact ⟨_,Set.mem_univ _,rfl⟩

/-- The SAME overlap lies in the right node, by the actual chain glue relation. -/
theorem overlap_le_right (i : ℤ) :
    overlapOpen R I q hq ⟨i⟩ ≤ nodeOpen R I q hq (i+1) := by
  rw [overlapOpen_eq R I q hq (show (⟨i+1⟩ : ULift.{u} ℤ).down-(⟨i⟩ : ULift.{u} ℤ).down=1 by simp)]
  exact inf_le_right

/-- All original node coefficients restrict along the actual x chart. -/
theorem node_restrict_left (i : ℤ) :
    PresheafedSpace.IsOpenImmersion.invApp (nodeChart R I q hq ⟨i⟩).toHom ⊤ ≫
      (chain R I q hq).presheaf.map (homOfLE (overlap_le_left R I q hq i)).op =
    LocallyRingedSpace.Γ.map (annulusOverlapChart R I q).op ≫
      PresheafedSpace.IsOpenImmersion.invApp (overlapMap R I q hq ⟨i⟩).toHom ⊤ := by
  have h := GateAOpenImmersionSectionKernel.invApp_square
    (overlapMap R I q hq ⟨i⟩) (nodeChart R I q hq ⟨i⟩) (𝟙 (chain R I q hq))
    (annulusOverlapChart R I q) (by simp [GateASourceEtaLevelLine.overlapMap])
  simpa only [LocallyRingedSpace.id_toHom, PresheafedSpace.id_c_app,
    Functor.map_id, Category.comp_id, Category.id_comp] using h

/-- All original node coefficients restrict along the actual inverted y leg. -/
theorem node_restrict_right (i : ℤ) :
    PresheafedSpace.IsOpenImmersion.invApp (nodeChart R I q hq ⟨i+1⟩).toHom ⊤ ≫
      (chain R I q hq).presheaf.map (homOfLE (overlap_le_right R I q hq i)).op =
    LocallyRingedSpace.Γ.map
      ((annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I q).op ≫
      PresheafedSpace.IsOpenImmersion.invApp (overlapMap R I q hq ⟨i⟩).toHom ⊤ := by
  have hs : overlapMap R I q hq ⟨i⟩ ≫ 𝟙 (chain R I q hq) =
      ((annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I q) ≫ nodeChart R I q hq ⟨i+1⟩ := by
    simpa only [GateASourceEtaLevelLine.overlapMap, GateASourceEtaLevelLine.nodeChart,
      Category.comp_id, Category.assoc] using
      tateInv_chart_glue R I q hq I.fg_of_isNoetherianRing i
  have h := GateAOpenImmersionSectionKernel.invApp_square
    (overlapMap R I q hq ⟨i⟩) (nodeChart R I q hq ⟨i+1⟩) (𝟙 (chain R I q hq))
    ((annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
      annulusOverlapChartY R I q) hs
  simpa only [LocallyRingedSpace.id_toHom, PresheafedSpace.id_c_app,
    Functor.map_id, Category.comp_id, Category.id_comp] using h
end Iut.SourceFaithful.GateACanonicalActionTauRestriction
#print axioms Iut.SourceFaithful.GateACanonicalActionTauRestriction.overlap_le_left
#print axioms Iut.SourceFaithful.GateACanonicalActionTauRestriction.overlap_le_right
#print axioms Iut.SourceFaithful.GateACanonicalActionTauRestriction.node_restrict_left
#print axioms Iut.SourceFaithful.GateACanonicalActionTauRestriction.node_restrict_right
