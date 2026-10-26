module

public import RequestProject.Archimedean.OriginalStructureSheafComposition
public import RequestProject.Vasiu.IdealSheafModules
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

/-! Actual ideal-module/image comparison extracted from the original closed-section source. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- An actual SCHEME ISOMORPHISM induces an isomorphism
of structure-sheaf MODULES under direct image.
On EVERY open its component is the true ring-map
of the scheme isomorphism, not an unrelated scalar
equivalence. -/
theorem originalSchemeIsomorphism_structureSheafMap_isIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    IsIso (structureSheafMap f) := by
  apply (Scheme.Modules.Hom.isIso_iff_isIso_app).mpr
  intro U
  let e := AddEquiv.ofBijective (Scheme.Modules.Hom.app (structureSheafMap f) U).hom
    (by
      change Function.Bijective ((f.app U).hom)
      exact ConcreteCategory.bijective_of_isIso (f.app U))
  have hEq : e.toAddCommGrpIso.hom = Scheme.Modules.Hom.app (structureSheafMap f) U := rfl
  rw [← hEq]
  infer_instance

/-- The TRUE image comparison of a CLOSED IMMERSION is an
isomorphism of scheme-module pushforwards of the genuine
unit sheaf. No choice of presentation is used. -/
noncomputable def originalClosedImmersion_imageStructureIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    (Scheme.Modules.pushforward (f.imageι)).obj
      (SheafOfModules.unit f.image.ringCatSheaf) ≅
    (Scheme.Modules.pushforward f).obj
      (SheafOfModules.unit X.ringCatSheaf) := by
  let e := f.toImage
  let i := f.imageι
  letI : IsIso e := inferInstance
  have hMap : e ≫ i = f := f.toImage_imageι
  haveI : IsIso (structureSheafMap e) :=
    originalSchemeIsomorphism_structureSheafMap_isIso e
  exact (Scheme.Modules.pushforward i).mapIso
      (asIso (structureSheafMap e)) ≪≫
    (Scheme.Modules.pushforwardComp e i).app
      (SheafOfModules.unit X.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforwardCongr hMap).app
      (SheafOfModules.unit X.ringCatSheaf)

private theorem structureSheafMap_congr {X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : f = g) :
    structureSheafMap f ≫ (Scheme.Modules.pushforwardCongr h).hom.app
      (SheafOfModules.unit X.ringCatSheaf) = structureSheafMap g := by
  subst g
  apply Scheme.Modules.hom_ext
  intro U
  change (Scheme.Modules.Hom.app (structureSheafMap f) U) ≫
      (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
        (𝟙 (Opposite.op (f ⁻¹ᵁ U))) =
    Scheme.Modules.Hom.app (structureSheafMap f) U
  have hmap := CategoryTheory.Functor.map_id
    (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf))
    (Opposite.op (f ⁻¹ᵁ U))
  exact (congrArg (fun t => Scheme.Modules.Hom.app (structureSheafMap f) U ≫ t)
    hmap).trans (Category.comp_id _)

/-- The actual map O_Y→f_*O_X is the original closed
subscheme image map O_Y→f.imageι_*O_image followed
by the above canonical unit-sheaf pushforward iso.
This ties the two distinct ideal MODULE definitions
to the same literal scheme morphism. -/
theorem originalClosedImmersion_imageStructureIso_commutes
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    structureSheafMap f.imageι ≫
      (originalClosedImmersion_imageStructureIso f).hom =
    structureSheafMap f := by
  change structureSheafMap f.imageι ≫
    ((Scheme.Modules.pushforward f.imageι).map (structureSheafMap f.toImage) ≫
      (Scheme.Modules.pushforwardComp f.toImage f.imageι).hom.app
        (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pushforwardCongr f.toImage_imageι).hom.app
        (SheafOfModules.unit X.ringCatSheaf)) = structureSheafMap f
  calc
    _ = structureSheafMap (f.toImage ≫ f.imageι) ≫
        (Scheme.Modules.pushforwardCongr f.toImage_imageι).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
      simpa only [Category.assoc] using
        (congrArg (fun t => t ≫ (Scheme.Modules.pushforwardCongr f.toImage_imageι).hom.app
          (SheafOfModules.unit X.ringCatSheaf))
          (originalStructureSheafMap_comp f.toImage f.imageι)).symm
    _ = _ := structureSheafMap_congr f.toImage_imageι

/-- Consequently the ACTUAL ideal-module kernel of the
original closed immersion and that of its genuine
ideal-data subscheme are canonically ISOMORPHIC.
Neither source is silently identified definitionally. -/
noncomputable def originalClosedImmersion_idealModulesIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsClosedImmersion f] :
    immersionIdealSheaf f ≅ f.ker.toModules := by
  let e := originalClosedImmersion_imageStructureIso f
  have h : structureSheafMap f =
      structureSheafMap f.imageι ≫ e.hom :=
    (originalClosedImmersion_imageStructureIso_commutes f).symm
  change kernel (structureSheafMap f) ≅
    kernel (structureSheafMap f.imageι)
  exact kernel.congr
      (structureSheafMap f)
      (structureSheafMap f.imageι ≫ e.hom) h ≪≫
    kernelCompMono (structureSheafMap f.imageι) e.hom

end ArithCoh.Archimedean
