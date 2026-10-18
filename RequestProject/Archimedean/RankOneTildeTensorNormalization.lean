import RequestProject.Archimedean.RankOneTildeTensorComparison
import RequestProject.SerreLambda.SheafTensorSectionCore

/-! The framed affine tensor comparison preserves the actual sheafification
unit on literal module tensors. This is a normalization theorem for the
constructed map, not an assumed monoidal comparison. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Archimedean.RankOneTildeTensorComparison

section SheafUnit
variable {X : Scheme.{0}} (F : X.Modules)

local instance : MonoidalCategory (PresheafOfModules X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- The genuine sheaf tensor unit is adjoint to the original presheaf unit. -/
theorem leftUnit_homEquiv :
    sheafTensorHomEquiv (SheafOfModules.unit X.ringCatSheaf) F F
      (sheafTensorLeftUnitIso F).hom = (MonoidalCategory.leftUnitor F.val).hom := by
  change ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).homEquiv _ _)
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (MonoidalCategory.leftUnitor F.val).hom ≫
        (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit.app F) = _
  exact ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).homEquiv _ _).apply_symm_apply (MonoidalCategory.leftUnitor F.val).hom

/-- Pure tensor sections are sent to actual scalar multiplication. -/
theorem leftUnit_section (W : X.Opens) (r : Γ(X, W)) (x : Γ(F, W)) :
    (sheafTensorLeftUnitIso F).hom.app W
      (sheafTensorSection (SheafOfModules.unit X.ringCatSheaf) F W
        (r ⊗ₜ[Γ(X, W)] x)) = r • x := by
  rw [sheafTensorSection_post, leftUnit_homEquiv]
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply r x

end SheafUnit

variable {R : CommRingCat} (M N : ModuleCat R)
variable (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)

/-- The affine frame carries the original module section to its genuine
structure-sheaf scalar, on every open. -/
theorem tildeFrame_toOpen (e : M ≃ₗ[R] R) (W : (Spec R).Opens) (x : M) :
    (tildeFrame M e).hom.app W (tilde.toOpen M W x) =
      algebraMap R Γ(Spec R, W) (e x) := by
  have h := congrArg (fun k => k x) (tilde.toOpen_map_app e.toModuleIso.hom W)
  exact h

/-- The constructed affine tensor comparison sends literal module tensors
to their literal tilde sections. The sheafification unit remains explicit. -/
theorem tildeTensorIso_section_toOpen (W : (Spec R).Opens) (x : M) (y : N) :
    (tildeTensorIso M N eM eN).hom.app W
      (sheafTensorSection (tilde M) (tilde N) W
        (tilde.toOpen M W x ⊗ₜ[Γ(Spec R, W)] tilde.toOpen N W y)) =
      tilde.toOpen (ModuleCat.of R (M ⊗[R] N)) W (x ⊗ₜ[R] y) := by
  let z := sheafTensorSection (tilde M) (tilde N) W
    (tilde.toOpen M W x ⊗ₜ[Γ(Spec R, W)] tilde.toOpen N W y)
  let E := tildeFrame (ModuleCat.of R (M ⊗[R] N)) (tensorCoordinate M N eM eN)
  apply (ConcreteCategory.bijective_of_isIso (E.hom.app W)).1
  have hs := congrArg (fun k : sheafTensor (tilde M) (tilde N) ⟶
      SheafOfModules.unit (Spec R).ringCatSheaf => k.app W z)
    (tildeTensorIso_frame_square M N eM eN)
  change E.hom.app W ((tildeTensorIso M N eM eN).hom.app W z) =
    (sheafTensorLeftUnitIso (SheafOfModules.unit (Spec R).ringCatSheaf)).hom.app W
      ((sheafTensorMap (tildeFrame M eM).hom (tildeFrame N eN).hom).app W z) at hs
  change E.hom.app W ((tildeTensorIso M N eM eN).hom.app W z) = _
  rw [hs]
  dsimp only [z]
  rw [sheafTensorSection_map, leftUnit_section,
    tildeFrame_toOpen, tildeFrame_toOpen]
  change algebraMap R Γ(Spec R, W) (eM x) * algebraMap R Γ(Spec R, W) (eN y) =
    E.hom.app W (tilde.toOpen (ModuleCat.of R (M ⊗[R] N)) W (x ⊗ₜ[R] y))
  rw [show E.hom.app W (tilde.toOpen (ModuleCat.of R (M ⊗[R] N)) W (x ⊗ₜ[R] y)) =
      algebraMap R Γ(Spec R, W) (tensorCoordinate M N eM eN (x ⊗ₜ[R] y)) from
    tildeFrame_toOpen (ModuleCat.of R (M ⊗[R] N)) (tensorCoordinate M N eM eN) W _]
  rw [tensorCoordinate_tmul, map_mul]

end ArithCoh.Archimedean.RankOneTildeTensorComparison
