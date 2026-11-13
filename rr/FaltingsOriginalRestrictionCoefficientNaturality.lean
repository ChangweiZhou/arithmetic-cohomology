import RequestProject.ClosedImmersion.DerivedTransport

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Faltings.RiemannRochConstruction
/-- One exact composite natural transformation, with opaque functor data.
This is only the restriction unit followed by the supplied coefficient iso. -/
private theorem originalRestrictionCoefficientComposite_naturality
    {W X Y : Scheme} (i : X ⟶ Y) [IsOpenImmersion i]
    (F : W.Modules ⥤ Y.Modules) (G : W.Modules ⥤ X.Modules)
    (e : F ⋙ Scheme.Modules.restrictFunctor i ≅ G)
    {L L' : W.Modules} (u : L ⟶ L') :
    F.map u ≫ ((Scheme.Modules.restrictAdjunction i).unit.app (F.obj L') ≫
      (Scheme.Modules.pushforward i).map (e.app L').hom) =
    ((Scheme.Modules.restrictAdjunction i).unit.app (F.obj L) ≫
      (Scheme.Modules.pushforward i).map (e.app L).hom) ≫
        (Scheme.Modules.pushforward i).map (G.map u) := by
  dbg_trace "COEFFICIENT GENERIC: exact target elaborated"
  let P := Scheme.Modules.pushforward i
  let η : F ⟶ G ⋙ P :=
    (CategoryTheory.Functor.rightUnitor F).inv ≫
      CategoryTheory.Functor.whiskerLeft F (Scheme.Modules.restrictAdjunction i).unit ≫
      (CategoryTheory.Functor.associator F (Scheme.Modules.restrictFunctor i) P).inv ≫
      CategoryTheory.Functor.whiskerRight e.hom P
  have h := η.naturality u
  simpa only [η, NatTrans.comp_app, CategoryTheory.Functor.rightUnitor_inv_app,
    CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.associator_inv_app,
    CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Functor.comp_map,
    Category.id_comp, Category.comp_id, Iso.app_hom] using h


#print axioms originalRestrictionCoefficientComposite_naturality
end ArithCoh.Faltings.RiemannRochConstruction
