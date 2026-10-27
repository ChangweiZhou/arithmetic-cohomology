import Mathlib.Geometry.RingedSpace.OpenImmersion

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u
namespace Iut.SourceFaithful.GateAOpenImmersionSectionKernel
section Basic
variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
  [LocallyRingedSpace.IsOpenImmersion f]

theorem invApp_isIso (U : Opens X) :
    IsIso (PresheafedSpace.IsOpenImmersion.invApp f.toHom U) := by
  infer_instance

def sectionRingEquiv (U : Opens X) :
    X.presheaf.obj (op U) ≃+* Y.presheaf.obj (op
      ((PresheafedSpace.IsOpenImmersion.opensFunctor f.toHom).obj U)) :=
  CategoryTheory.Iso.commRingCatIsoToRingEquiv
    (asIso (PresheafedSpace.IsOpenImmersion.invApp f.toHom U))

theorem sectionRingEquiv_apply (U : Opens X) (x : X.presheaf.obj (op U)) :
    sectionRingEquiv f U x =
      (PresheafedSpace.IsOpenImmersion.invApp f.toHom U).hom x := rfl
end Basic
section Square
variable {U V X Y : LocallyRingedSpace.{u}}
  (a : V ⟶ Y) (b : U ⟶ X) (f : Y ⟶ X) (g : V ⟶ U)
  [LocallyRingedSpace.IsOpenImmersion a] [LocallyRingedSpace.IsOpenImmersion b]
  (hs : a ≫ f = g ≫ b)

abbrev imageTop (i : U ⟶ X) [LocallyRingedSpace.IsOpenImmersion i] : Opens X :=
  (PresheafedSpace.IsOpenImmersion.opensFunctor i.toHom).obj ⊤

include g hs in
private theorem image_le_preimage : imageTop a ≤ (Opens.map f.base).obj (imageTop b) := by
  intro y hy
  change y ∈ Set.image a.base Set.univ at hy
  obtain ⟨v, _, rfl⟩ := hy
  change f.base (a.base v) ∈ Set.image b.base Set.univ
  exact ⟨g.base v, Set.mem_univ _,
    (congrArg (fun t : V ⟶ X => t.base v) hs).symm⟩

private theorem preimage_image_top (i : U ⟶ X) [LocallyRingedSpace.IsOpenImmersion i] :
    (Opens.map i.base).obj (imageTop i) = ⊤ := by
  apply top_unique
  intro x _
  change i.base x ∈ Set.image i.base Set.univ
  exact ⟨x, Set.mem_univ _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Ringed-space section naturality for the original gluing application. -/
theorem invApp_square :
    PresheafedSpace.IsOpenImmersion.invApp b.toHom ⊤ ≫
        f.c.app (op (imageTop b)) ≫
          Y.presheaf.map (homOfLE (image_le_preimage a b f g hs)).op =
      LocallyRingedSpace.Γ.map g.op ≫
        PresheafedSpace.IsOpenImmersion.invApp a.toHom ⊤ := by
  letI : IsIso (PresheafedSpace.IsOpenImmersion.invApp b.toHom ⊤) :=
    invApp_isIso b ⊤
  have hc := PresheafedSpace.congr_app
    (congrArg (fun t : V ⟶ X => t.toHom) hs) (op (imageTop b))
  simp only [LocallyRingedSpace.comp_toHom, PresheafedSpace.comp_c_app] at hc
  have ha : (Opens.map a.base).obj ((Opens.map f.base).obj (imageTop b)) = ⊤ := by
    apply top_unique
    intro v _
    exact image_le_preimage a b f g hs ⟨v, Set.mem_univ _, rfl⟩
  have hb := preimage_image_top b
  have hY :
      (homOfLE (Set.image_preimage_subset a.base
        ((Opens.map f.base).obj (imageTop b)).1)).op ≫
          (PresheafedSpace.IsOpenImmersion.opensFunctor a.toHom).op.map
            (eqToHom (congrArg op ha)) =
        (homOfLE (image_le_preimage a b f g hs)).op := Subsingleton.elim _ _
  have hct := congrArg
    (fun t => PresheafedSpace.IsOpenImmersion.invApp b.toHom ⊤ ≫ t ≫
      V.presheaf.map (eqToHom (congrArg op ha)) ≫
        PresheafedSpace.IsOpenImmersion.invApp a.toHom ⊤) hc
  simp only [Category.assoc] at hct
  erw [PresheafedSpace.IsOpenImmersion.inv_naturality a.toHom
      (eqToHom (congrArg op ha)),
    PresheafedSpace.IsOpenImmersion.app_invApp_assoc] at hct
  erw [← PresheafedSpace.IsOpenImmersion.inv_naturality a.toHom
      (eqToHom (congrArg op ha)),
    PresheafedSpace.IsOpenImmersion.invApp_app_assoc b.toHom,
    g.c.naturality_assoc] at hct
  rw [← Y.presheaf.map_comp] at hct
  erw [hY] at hct
  simpa only [← Functor.map_comp, Category.assoc, ha, hb, Opens.map_top, eqToHom_map,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Functor.map_id, Category.comp_id,
    Category.id_comp, LocallyRingedSpace.Γ_map_op] using hct

end Square
end Iut.SourceFaithful.GateAOpenImmersionSectionKernel
#print axioms Iut.SourceFaithful.GateAOpenImmersionSectionKernel.invApp_isIso
#print axioms Iut.SourceFaithful.GateAOpenImmersionSectionKernel.sectionRingEquiv
#print axioms Iut.SourceFaithful.GateAOpenImmersionSectionKernel.sectionRingEquiv_apply

#print axioms Iut.SourceFaithful.GateAOpenImmersionSectionKernel.invApp_square
