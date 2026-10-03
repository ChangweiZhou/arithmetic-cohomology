module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Actual tensor products of module sheaves

The tensor product is the sheafification of the sectionwise tensor presheaf.
No sectionwise tensor presheaf is silently asserted to satisfy sheaf descent.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
universe u
variable {X : Scheme.{u}}

local instance : CategoryTheory.MonoidalCategory
    (PresheafOfModules.{u} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- Tensor product in actual O-module sheaves. -/
def sheafTensor (F G : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val)

/-- Functoriality of the actual tensor sheaf. -/
def sheafTensorMap {F F' G G' : X.Modules} (f : F ⟶ F') (g : G ⟶ G') :
    sheafTensor F G ⟶ sheafTensor F' G' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
    (PresheafOfModules.Monoidal.tensorHom f.val g.val)

@[simp] theorem sheafTensorMap_id (F G : X.Modules) :
    sheafTensorMap (𝟙 F) (𝟙 G) = 𝟙 (sheafTensor F G) := by
  change (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
    (PresheafOfModules.Monoidal.tensorHom (𝟙 F.val) (𝟙 G.val)) = _
  rw [show PresheafOfModules.Monoidal.tensorHom (𝟙 F.val) (𝟙 G.val) =
      𝟙 (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val) from
    CategoryTheory.MonoidalCategory.id_tensorHom_id F.val G.val]
  exact CategoryTheory.Functor.map_id _ _

@[simp] theorem sheafTensorMap_comp {F F' F'' G G' G'' : X.Modules}
    (f : F ⟶ F') (f' : F' ⟶ F'') (g : G ⟶ G') (g' : G' ⟶ G'') :
    sheafTensorMap (f ≫ f') (g ≫ g') =
      sheafTensorMap f g ≫ sheafTensorMap f' g' := by
  unfold sheafTensorMap
  rw [show PresheafOfModules.Monoidal.tensorHom (f ≫ f').val (g ≫ g').val =
      PresheafOfModules.Monoidal.tensorHom f.val g.val ≫
        PresheafOfModules.Monoidal.tensorHom f'.val g'.val from
    (CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom
      (C := PresheafOfModules.{u} X.ringCatSheaf.val) f.val g.val f'.val g'.val).symm]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- Tensoring two actual sheaf isomorphisms. -/
def sheafTensorIso {F F' G G' : X.Modules} (f : F ≅ F') (g : G ≅ G') :
    sheafTensor F G ≅ sheafTensor F' G' where
  hom := sheafTensorMap f.hom g.hom
  inv := sheafTensorMap f.inv g.inv
  hom_inv_id := by rw [← sheafTensorMap_comp]; simp
  inv_hom_id := by rw [← sheafTensorMap_comp]; simp

/-- Universal property: maps out of the tensor sheaf are exactly maps out of
its sectionwise tensor presheaf into the given target sheaf. The identity
restriction-of-scalars is explicit to match the pinned API exactly. -/
def sheafTensorHomEquiv (F G H : X.Modules) :
    (sheafTensor F G ⟶ H) ≃
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val ⟶
        (PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.val)).obj H.val) :=
  PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)

/-- A sectionwise bilinear morphism gives an actual sheaf morphism. -/
def sheafTensorLift (F G H : X.Modules)
    (b : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val ⟶
      (PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.val)).obj H.val) :
    sheafTensor F G ⟶ H :=
  (sheafTensorHomEquiv F G H).symm b

@[simp] theorem sheafTensorLift_spec (F G H : X.Modules)
    (b : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val ⟶
      (PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.val)).obj H.val) :
    sheafTensorHomEquiv F G H (sheafTensorLift F G H b) = b :=
  (sheafTensorHomEquiv F G H).apply_symm_apply b

/-- Sheafification of the underlying presheaf of a sheaf is canonically that sheaf. -/
def sheafifyUnderlyingIso (F : X.Modules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj F.val ≅ F :=
  asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit.app F)

/-- The actual left unit isomorphism for the tensor sheaf. -/
def sheafTensorLeftUnitIso (F : X.Modules) :
    sheafTensor (SheafOfModules.unit X.ringCatSheaf) F ≅ F :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (CategoryTheory.MonoidalCategory.leftUnitor F.val) ≪≫ sheafifyUnderlyingIso F

/-- The actual right unit isomorphism for the tensor sheaf. -/
def sheafTensorRightUnitIso (F : X.Modules) :
    sheafTensor F (SheafOfModules.unit X.ringCatSheaf) ≅ F :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (CategoryTheory.MonoidalCategory.rightUnitor F.val) ≪≫ sheafifyUnderlyingIso F

end ArithCoh.RelativeCanonical
