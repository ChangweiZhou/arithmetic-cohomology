import GateAOpenImmersionComposition
/-! UNVERIFIED DRAFT: restrict a global original node coefficient to the
actual composite image and express it through the actual overlap pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateACompositeSectionRestriction
variable {Z X Y : PresheafedSpace CommRingCat.{u}}
  (g : Z ⟶ X) (f : X ⟶ Y)
  [PresheafedSpace.IsOpenImmersion g] [PresheafedSpace.IsOpenImmersion f]

/-- The original node section restricted to the actual overlap is the
inverse section map of the actual composite, applied to its original pullback.
Only the equality of literal image opens is transported. -/
theorem restrict_invApp_top (s : X.presheaf.obj (op (⊤ : Opens X))) :
    (Y.presheaf.map (eqToHom (congrArg op
      (GateAOpenImmersionComposition.image_comp g f (⊤ : Opens Z))))).hom
      ((PresheafedSpace.IsOpenImmersion.invApp (g ≫ f) ⊤).hom
        ((g.c.app (op (⊤ : Opens X))).hom s)) =
    (Y.presheaf.map ((PresheafedSpace.IsOpenImmersion.opensFunctor f).op.map
      (homOfLE (show (PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤ ≤ ⊤
        from le_top)).op)).hom
      ((PresheafedSpace.IsOpenImmersion.invApp f ⊤).hom s) := by
  have hc := congrArg (fun k : Z.presheaf.obj (op (⊤ : Opens Z)) ⟶
      Y.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f).obj
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤))) =>
      k.hom ((g.c.app (op (⊤ : Opens X))).hom s))
    (GateAOpenImmersionComposition.invApp_comp g f (⊤ : Opens Z))
  have hg := congrArg (fun k : X.presheaf.obj (op (⊤ : Opens X)) ⟶
      X.presheaf.obj (op ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤)) =>
      k.hom s)
    (PresheafedSpace.IsOpenImmersion.app_invApp g (⊤ : Opens X))
  calc
    _ = (PresheafedSpace.IsOpenImmersion.invApp f
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤)).hom
        ((PresheafedSpace.IsOpenImmersion.invApp g ⊤).hom
          ((g.c.app (op (⊤ : Opens X))).hom s)) := hc
    _ = (PresheafedSpace.IsOpenImmersion.invApp f
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤)).hom
        ((X.presheaf.map (homOfLE (show
          (PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤ ≤ ⊤ from le_top)).op).hom s) :=
      congrArg (fun a => (PresheafedSpace.IsOpenImmersion.invApp f
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤)).hom a) hg
    _ = _ := GateAFormalChartSections.invApp_restrict f ⊤
      ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj ⊤) le_top s
end Iut.SourceFaithful.GateACompositeSectionRestriction
#print axioms Iut.SourceFaithful.GateACompositeSectionRestriction.restrict_invApp_top
