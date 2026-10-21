import GateACompositeSectionRestriction
/-! UNVERIFIED DRAFT: direct common-image version of original section
restriction, avoiding image-equality transports in downstream native statements. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateADirectOverlapRestriction
variable {Z X Y : PresheafedSpace CommRingCat.{u}}
  (g : Z ⟶ X) (f : X ⟶ Y)
  [PresheafedSpace.IsOpenImmersion g] [PresheafedSpace.IsOpenImmersion f]

theorem compositeImage_le :
    (PresheafedSpace.IsOpenImmersion.opensFunctor (g ≫ f)).obj ⊤ ≤
      (PresheafedSpace.IsOpenImmersion.opensFunctor f).obj ⊤ := by
  rintro y ⟨z,hz,rfl⟩
  exact ⟨g.base z, trivial, rfl⟩

/-- The direct section identity on the SAME original composite image open. -/
theorem restrict_invApp_comp_top (s : X.presheaf.obj (op (⊤ : Opens X))) :
    (PresheafedSpace.IsOpenImmersion.invApp (g ≫ f) ⊤).hom
      ((g.c.app (op (⊤ : Opens X))).hom s) =
    (Y.presheaf.map (homOfLE (compositeImage_le g f)).op).hom
      ((PresheafedSpace.IsOpenImmersion.invApp f ⊤).hom s) := by
  let e := congrArg op (GateAOpenImmersionComposition.image_comp g f (⊤ : Opens Z))
  have hc := GateACompositeSectionRestriction.restrict_invApp_top g f s
  have hd := congrArg (fun a => (Y.presheaf.map (eqToHom e.symm)).hom a) hc
  change ((Y.presheaf.map (eqToHom e) ≫ Y.presheaf.map (eqToHom e.symm)).hom
    ((PresheafedSpace.IsOpenImmersion.invApp (g ≫ f) ⊤).hom
      ((g.c.app (op (⊤ : Opens X))).hom s))) = _ at hd
  rw [← Functor.map_comp] at hd
  simp only [eqToHom_trans, eqToHom_refl, Functor.map_id] at hd
  change _ = ((Y.presheaf.map _ ≫ Y.presheaf.map _).hom
    ((PresheafedSpace.IsOpenImmersion.invApp f ⊤).hom s)) at hd
  rw [← Functor.map_comp] at hd
  have he : (PresheafedSpace.IsOpenImmersion.opensFunctor f).op.map
      (homOfLE (show (PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤ ≤ ⊤
        from le_top)).op ≫ eqToHom e.symm =
      (homOfLE (compositeImage_le g f)).op := Subsingleton.elim _ _
  rw [he] at hd
  rw [Y.presheaf.map_id] at hd
  exact hd
end Iut.SourceFaithful.GateADirectOverlapRestriction
#print axioms Iut.SourceFaithful.GateADirectOverlapRestriction.restrict_invApp_comp_top
