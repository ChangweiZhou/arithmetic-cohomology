import LocalSourceBindingFormalThetaDomain


-- Narrow pullback-image lemmas from Oka's Apache-2.0 OpenImmersion module.
-- The broad module also redeclares the vendor isoOfRangeEq, so cannot be imported.
open CategoryTheory Limits
universe u
namespace Iut.SourceFaithful.GateAOpenImage
variable {X Z W : AlgebraicGeometry.LocallyRingedSpace.{u}}
  (f : X ⟶ Z) (h : W ⟶ Z) [AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion f]
open AlgebraicGeometry
instance preservesPullback_forgetToTop :
    PreservesLimit (cospan f h) LocallyRingedSpace.forgetToTop := by
  delta LocallyRingedSpace.forgetToTop
  exact LocallyRingedSpace.IsOpenImmersion.forgetToTop_preservesPullback_of_left f h

set_option backward.isDefEq.respectTransparency false in
/-- **The image of the second projection of a pullback along an open immersion is the preimage
of the image.** Transcribed from `AlgebraicGeometry.IsOpenImmersion.range_pullbackSnd`. -/
theorem range_pullbackSnd :
    Set.range (pullback.snd f h).base = h.base ⁻¹' (Set.range f.base) := by
  rw [← show _ = (pullback.snd f h).base from
    PreservesPullback.iso_hom_snd LocallyRingedSpace.forgetToTop f h, TopCat.coe_comp,
    Set.range_comp, Set.range_eq_univ.mpr,
    ← @Set.preimage_univ _ _ (pullback.fst f.base h.base)]
  · erw [TopCat.pullback_snd_image_fst_preimage]
    rw [Set.image_univ]
    rfl
  rw [← TopCat.epi_iff_surjective]
  infer_instance

/-- **The image of the pullback of two open immersions is the intersection of their images.**

This is the fact that makes the pullback of two open subspace inclusions identifiable: with
`isoOfRangeEq` it says the pullback of `X|U ⟶ X` and `X|V ⟶ X` is `X|(U ⊓ V)`. -/
theorem range_pullback_to_base_of_left :
    Set.range (pullback.fst f h ≫ f).base = Set.range f.base ∩ Set.range h.base := by
  rw [pullback.condition, LocallyRingedSpace.comp_base, TopCat.coe_comp, Set.range_comp,
    range_pullbackSnd, Set.image_preimage_eq_inter_range]

/-- Remove the assembled gluing cast before instantiating a large formal model. -/
theorem range_assembled_f_comp (G : CategoryTheory.GlueData' LocallyRingedSpace.{u})
    {i j : G.J} (hij : i ≠ j) {Z : LocallyRingedSpace.{u}} (k : G.U i ⟶ Z) :
    Set.range ((CategoryTheory.GlueData.ofGlueData' G).f i j ≫ k).base =
      Set.range (G.f i j hij ≫ k).base := by
  simp only [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f', dif_neg hij]
  rw [Category.assoc]
  exact LocallyRingedSpace.range_eqToHom_comp_base _ _

open AlgebraicGeometry FormalSpectrum in
/-- The adjacent assembled leg has the original overlap image after any actual node map. -/
theorem range_tate_forward_comp (R : Type u) [CommRing R] (I : Ideal R) (q : R)
    (hq : q ∈ I) (hI : I.FG) {i j : ULift.{u} ℤ} (hij : j.down-i.down=1)
    {Z : LocallyRingedSpace.{u}}
    (k : locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶ Z) :
    Set.range (((CategoryTheory.GlueData.ofGlueData'
      (tateChainInvGlueData' R I q hq hI)).f i j) ≫ k).base =
      Set.range (annulusOverlapChart R I q ≫ k).base := by
  have hne : i ≠ j := by intro he; subst j; simp at hij
  rw [range_assembled_f_comp (tateChainInvGlueData' R I q hq hI) hne k]
  change Set.range (tateF R I q i j ≫ k).base = _
  rw [tateF_forward R I q hij, Category.assoc]
  exact LocallyRingedSpace.range_eqToHom_comp_base _ _


theorem triple_set_empty {α : Type*} (A B C : Set α)
    (h : (A ∩ B) ∩ (A ∩ C) = ∅) : (A ∩ B) ∩ C = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨ha,hb⟩,hc⟩
  have hx : x ∈ (A ∩ B) ∩ (A ∩ C) := ⟨⟨ha,hb⟩,ha,hc⟩
  rw [h] at hx
  exact hx

theorem triple_empty_of_overlap {α : Type*} (A B C X Y : Set α)
    (hX : X = A ∩ B) (hY : Y = A ∩ C) (hd : Disjoint X Y) :
    (A ∩ B) ∩ C = ∅ := by
  rw [hX,hY] at hd
  exact triple_set_empty A B C (Set.disjoint_iff_inter_eq_empty.mp hd)

end Iut.SourceFaithful.GateAOpenImage

#print axioms Iut.SourceFaithful.GateAOpenImage.range_tate_forward_comp
