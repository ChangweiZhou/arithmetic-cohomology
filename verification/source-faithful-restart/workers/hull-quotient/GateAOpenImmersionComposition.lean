import GateAFormalChartSections

/-! Inverse section maps for the original composition of open immersions.
The only transport is the equality of the literal image opens. This is the
sheaf composition edge needed for original node-coefficient gluing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAOpenImmersionComposition

variable {Z X Y : PresheafedSpace CommRingCat.{u}}
  (g : Z ⟶ X) (f : X ⟶ Y)
  [PresheafedSpace.IsOpenImmersion g] [PresheafedSpace.IsOpenImmersion f]

/-- The actual composite image is the iterated actual image. -/
theorem image_comp (U : Opens Z) :
    (PresheafedSpace.IsOpenImmersion.opensFunctor (g ≫ f)).obj U =
      (PresheafedSpace.IsOpenImmersion.opensFunctor f).obj
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj U) := by
  apply Opens.ext
  change (f.base ∘ g.base) '' (U : Set Z) = f.base '' (g.base '' (U : Set Z))
  exact Set.image_comp f.base g.base (U : Set Z)

/-- The inverse section map of the actual composite is the composite of the
original inverse section maps, after transport along the actual image equality. -/
theorem invApp_comp (U : Opens Z) :
    PresheafedSpace.IsOpenImmersion.invApp (g ≫ f) U ≫
      Y.presheaf.map (eqToHom (congrArg op (image_comp g f U))) =
    PresheafedSpace.IsOpenImmersion.invApp g U ≫
      PresheafedSpace.IsOpenImmersion.invApp f
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj U) := by
  letI : IsIso ((g ≫ f).c.app
      (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f).obj
        ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj U)))) :=
    PresheafedSpace.IsOpenImmersion.c_iso' (g ≫ f) U (image_comp g f U).symm
  apply (cancel_mono ((g ≫ f).c.app
    (op ((PresheafedSpace.IsOpenImmersion.opensFunctor f).obj
      ((PresheafedSpace.IsOpenImmersion.opensFunctor g).obj U))))).mp
  rw [Category.assoc, (g ≫ f).c.naturality]
  rw [← Category.assoc, PresheafedSpace.IsOpenImmersion.invApp_app]
  simp only [PresheafedSpace.comp_c_app, Category.assoc]
  rw [PresheafedSpace.IsOpenImmersion.invApp_app_assoc]
  erw [g.c.naturality]
  rw [PresheafedSpace.IsOpenImmersion.invApp_app_assoc]
  simp only [TopCat.Presheaf.pushforward_obj_map, ← Z.presheaf.map_comp]
  congr 1

end Iut.SourceFaithful.GateAOpenImmersionComposition
#print axioms Iut.SourceFaithful.GateAOpenImmersionComposition.image_comp
#print axioms Iut.SourceFaithful.GateAOpenImmersionComposition.invApp_comp
