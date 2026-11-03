import RequestProject.Round4E.ProjectiveCurve
import RequestProject.RelativeCanonical.SheafTensor

/-! The unit square for the ACTUAL sheafified tensor on the original curve.
This uses presheaf unitor naturality and the sheafification counit, rather
than assuming compatibility of supplied geometric tensor/unit isomorphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
local instance : MonoidalCategory (PresheafOfModules.{0} C.X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := C.X.presheaf)

theorem arithmeticTensorLeftUnit_naturality {N N' : C.X.Modules} (f : N ⟶ N') :
    sheafTensorMap (𝟙 (SheafOfModules.unit C.X.ringCatSheaf)) f ≫
      (sheafTensorLeftUnitIso N').hom = (sheafTensorLeftUnitIso N).hom ≫ f := by
  let S := PresheafOfModules.sheafification (𝟙 C.X.ringCatSheaf.val)
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 C.X.ringCatSheaf.val)
  change S.map (PresheafOfModules.Monoidal.tensorHom (𝟙 _) f.val) ≫
      (S.map (MonoidalCategory.leftUnitor N'.val).hom ≫ A.counit.app N') =
    (S.map (MonoidalCategory.leftUnitor N.val).hom ≫ A.counit.app N) ≫ f
  rw [← Category.assoc, ← Functor.map_comp]
  rw [show PresheafOfModules.Monoidal.tensorHom (𝟙 _) f.val ≫
      (MonoidalCategory.leftUnitor N'.val).hom =
        (MonoidalCategory.leftUnitor N.val).hom ≫ f.val from by
          simpa only [MonoidalCategory.id_tensorHom] using
            MonoidalCategory.leftUnitor_naturality f.val]
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun q => S.map (MonoidalCategory.leftUnitor N.val).hom ≫ q)
    (A.counit.naturality f)

theorem arithmeticTensorLeftUnit_iso_naturality {N N' : C.X.Modules} (e : N ≅ N') :
    sheafTensorIso (Iso.refl (SheafOfModules.unit C.X.ringCatSheaf)) e ≪≫
      sheafTensorLeftUnitIso N' = sheafTensorLeftUnitIso N ≪≫ e := by
  apply Iso.ext
  exact arithmeticTensorLeftUnit_naturality C e.hom

end ArithCoh.Deligne
