import RequestProject.RelativeCanonical.SheafTensor
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Tensor comparison for genuinely framed affine line modules

The frames in the application are the already constructed original normal
and ambient determinant coordinates. This comparison uses the actual
sheaf tensor product, its canonical unit, and the tensor product of the
module coordinates. Its section normalization is proved separately below.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Archimedean.RankOneTildeTensorComparison

variable {R : CommRingCat} (M N : ModuleCat R)
variable (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)

/-- The module tensor coordinate is actual multiplication of the two factor
coordinates, in the given factor order. -/
def tensorCoordinate : (M ⊗[R] N) ≃ₗ[R] R :=
  (TensorProduct.congr eM eN).trans (TensorProduct.lid R R)

@[simp] theorem tensorCoordinate_tmul (x : M) (y : N) :
    tensorCoordinate M N eM eN (x ⊗ₜ[R] y) = eM x * eN y := rfl

/-- The genuine affine sheaf frame induced by a module coordinate. -/
def tildeFrame (e : M ≃ₗ[R] R) :
    tilde M ≅ SheafOfModules.unit (Spec R).ringCatSheaf :=
  (tilde.functor R).mapIso e.toModuleIso ≪≫ tildeSelf

/-- The actual sheaf-tensor comparison, with explicit framed multiplication.
No sectionwise tensor presheaf is silently treated as a sheaf. -/
def tildeTensorIso :
    sheafTensor (tilde M) (tilde N) ≅ tilde (ModuleCat.of R (M ⊗[R] N)) :=
  sheafTensorIso (tildeFrame M eM) (tildeFrame N eN) ≪≫
    sheafTensorLeftUnitIso (SheafOfModules.unit (Spec R).ringCatSheaf) ≪≫
    (tildeFrame (ModuleCat.of R (M ⊗[R] N)) (tensorCoordinate M N eM eN)).symm

/-- Its defining frame square uses the genuine sheaf tensor unit. -/
theorem tildeTensorIso_frame_square :
    (tildeTensorIso M N eM eN).hom ≫
      (tildeFrame (ModuleCat.of R (M ⊗[R] N)) (tensorCoordinate M N eM eN)).hom =
    (sheafTensorIso (tildeFrame M eM) (tildeFrame N eN)).hom ≫
      (sheafTensorLeftUnitIso (SheafOfModules.unit (Spec R).ringCatSheaf)).hom := by
  simp only [tildeTensorIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ArithCoh.Archimedean.RankOneTildeTensorComparison
