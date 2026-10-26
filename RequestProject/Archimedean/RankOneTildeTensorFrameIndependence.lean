import RequestProject.Archimedean.RankOneTildeTensorNormalization
import RequestProject.RelativeCanonical.OriginalLineFrameHomExt

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Frame independence of the constructed affine tensor comparison

The source is an actually framed line. Its top unit is the sheafification
unit applied to the tensor of the two module-frame generators. The checked
pure-tensor normalization therefore determines the comparison independently
of both chosen module coordinates. No tensor compatibility is assumed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Archimedean.RankOneTildeTensorComparison

variable {R : CommRingCat.{0}} (M N : ModuleCat.{0} R)

/-- A literal generator of the framed tensor line. -/
def tensorFrameGenerator (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R) :
    Γ(sheafTensor (tilde M) (tilde N), ⊤) :=
  sheafTensorSection (tilde M) (tilde N) ⊤
    (tilde.toOpen M ⊤ (eM.symm 1) ⊗ₜ[Γ(Spec R, ⊤)]
      tilde.toOpen N ⊤ (eN.symm 1))

/-- Equality on the actual framed generator determines a sheaf map. -/
theorem tensorFrameGenerator_hom_ext
    (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)
    {P : (Spec R).Modules} (u v : sheafTensor (tilde M) (tilde N) ⟶ P)
    (huv : u.app ⊤ (tensorFrameGenerator M N eM eN) =
      v.app ⊤ (tensorFrameGenerator M N eM eN)) : u = v := by
  let E : sheafTensor (tilde M) (tilde N) ≅
      SheafOfModules.unit (Spec R).ringCatSheaf :=
    sheafTensorIso (tildeFrame M eM) (tildeFrame N eN) ≪≫
      sheafTensorLeftUnitIso (SheafOfModules.unit (Spec R).ringCatSheaf)
  have hz : E.hom.app ⊤ (tensorFrameGenerator M N eM eN) =
      (1 : Γ(Spec R, ⊤)) := by
    change
      (sheafTensorLeftUnitIso (SheafOfModules.unit (Spec R).ringCatSheaf)).hom.app ⊤
        ((sheafTensorMap (tildeFrame M eM).hom (tildeFrame N eN).hom).app ⊤
          (sheafTensorSection (tilde M) (tilde N) ⊤
            (tilde.toOpen M ⊤ (eM.symm 1) ⊗ₜ[Γ(Spec R, ⊤)]
              tilde.toOpen N ⊤ (eN.symm 1)))) = (1 : Γ(Spec R, ⊤))
    rw [sheafTensorSection_map, leftUnit_section,
      tildeFrame_toOpen, tildeFrame_toOpen]
    simp only [LinearEquiv.apply_symm_apply, map_one, one_smul]
  have hzInv : E.inv.app ⊤ (1 : Γ(Spec R, ⊤)) =
      tensorFrameGenerator M N eM eN := by
    have h := congrArg
      (fun q : sheafTensor (tilde M) (tilde N) ⟶
        sheafTensor (tilde M) (tilde N) =>
          q.app ⊤ (tensorFrameGenerator M N eM eN)) E.hom_inv_id
    change E.inv.app ⊤ (E.hom.app ⊤ (tensorFrameGenerator M N eM eN)) =
      tensorFrameGenerator M N eM eN at h
    rwa [hz] at h
  apply (cancel_epi E.inv).mp
  apply unitHom_ext_top_one
  change u.app ⊤ (E.inv.app ⊤ (1 : Γ(Spec R, ⊤))) =
    v.app ⊤ (E.inv.app ⊤ (1 : Γ(Spec R, ⊤)))
  rw [hzInv]
  exact huv

/-- The actual affine sheaf tensor comparison is independent of both module
coordinates. -/
theorem tildeTensorIso_hom_frame_independent
    (eM eM' : M ≃ₗ[R] R) (eN eN' : N ≃ₗ[R] R) :
    (tildeTensorIso M N eM eN).hom =
      (tildeTensorIso M N eM' eN').hom := by
  apply tensorFrameGenerator_hom_ext M N eM eN
  exact (tildeTensorIso_section_toOpen M N eM eN ⊤
    (eM.symm 1) (eN.symm 1)).trans
      (tildeTensorIso_section_toOpen M N eM' eN' ⊤
        (eM.symm 1) (eN.symm 1)).symm

/-- Both maps of the genuine affine tensor isomorphism are independent of
the two coordinates used in its construction. -/
theorem tildeTensorIso_frame_independent
    (eM eM' : M ≃ₗ[R] R) (eN eN' : N ≃ₗ[R] R) :
    tildeTensorIso M N eM eN = tildeTensorIso M N eM' eN' := by
  apply Iso.ext
  exact tildeTensorIso_hom_frame_independent M N eM eM' eN eN'

/-- Naturality of the literal generating tensor section. -/
theorem sheafTensorMap_toOpen
    {M' N' : ModuleCat R} (f : M ⟶ M') (g : N ⟶ N') (x : M) (y : N) :
    (sheafTensorMap ((tilde.functor R).map f) ((tilde.functor R).map g)).app ⊤
      (sheafTensorSection (tilde M) (tilde N) ⊤
        (tilde.toOpen M ⊤ x ⊗ₜ[Γ(Spec R, ⊤)] tilde.toOpen N ⊤ y)) =
    sheafTensorSection (tilde M') (tilde N') ⊤
      (tilde.toOpen M' ⊤ (f x) ⊗ₜ[Γ(Spec R, ⊤)] tilde.toOpen N' ⊤ (g y)) := by
  erw [sheafTensorSection_map (X := Spec R) ((tilde.functor R).map f)
    ((tilde.functor R).map g) ⊤ (tilde.toOpen M ⊤ x) (tilde.toOpen N ⊤ y)]
  have hf := congrArg (fun u => u x) (tilde.toOpen_map_app f ⊤)
  have hg := congrArg (fun u => u y) (tilde.toOpen_map_app g ⊤)
  change ((tilde.functor R).map f).app ⊤ (tilde.toOpen M ⊤ x) =
    tilde.toOpen M' ⊤ (f x) at hf
  change ((tilde.functor R).map g).app ⊤ (tilde.toOpen N ⊤ y) =
    tilde.toOpen N' ⊤ (g y) at hg
  rw [hf,hg]
  rfl

/-- Tensor comparison naturality on the literal module-generator section. -/
theorem tildeTensorIso_natural_on_section
    {M' N' : ModuleCat R} (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)
    (eM' : M' ≃ₗ[R] R) (eN' : N' ≃ₗ[R] R)
    (f : M ⟶ M') (g : N ⟶ N') (x : M) (y : N) :
    (tildeTensorIso M' N' eM' eN').hom.app ⊤
      ((sheafTensorMap ((tilde.functor R).map f) ((tilde.functor R).map g)).app ⊤
        (sheafTensorSection (tilde M) (tilde N) ⊤
          (tilde.toOpen M ⊤ x ⊗ₜ[Γ(Spec R, ⊤)] tilde.toOpen N ⊤ y))) =
    ((tilde.functor R).map (ModuleCat.ofHom (TensorProduct.map f.hom g.hom))).app ⊤
      ((tildeTensorIso M N eM eN).hom.app ⊤
        (sheafTensorSection (tilde M) (tilde N) ⊤
          (tilde.toOpen M ⊤ x ⊗ₜ[Γ(Spec R, ⊤)] tilde.toOpen N ⊤ y))) := by
  have hl := congrArg ((tildeTensorIso M' N' eM' eN').hom.app ⊤)
    (sheafTensorMap_toOpen M N f g x y)
  have ht := tildeTensorIso_section_toOpen M' N' eM' eN' ⊤ (f x) (g y)
  have hr := congrArg
    (((tilde.functor R).map (ModuleCat.ofHom (TensorProduct.map f.hom g.hom))).app ⊤)
    (tildeTensorIso_section_toOpen M N eM eN ⊤ x y)
  have hm := congrArg (fun u => u (x ⊗ₜ[R] y))
    (tilde.toOpen_map_app (ModuleCat.ofHom (TensorProduct.map f.hom g.hom)) ⊤)
  exact (hl.trans ht).trans (hr.trans hm).symm

/-- Naturality for actual module maps, proved from the pure-section
normalization. It supplies the literal receiver-associativity square. -/
theorem tildeTensorIso_natural
    {M' N' : ModuleCat R} (eM : M ≃ₗ[R] R) (eN : N ≃ₗ[R] R)
    (eM' : M' ≃ₗ[R] R) (eN' : N' ≃ₗ[R] R)
    (f : M ⟶ M') (g : N ⟶ N') :
    sheafTensorMap ((tilde.functor R).map f) ((tilde.functor R).map g) ≫
      (tildeTensorIso M' N' eM' eN').hom =
    (tildeTensorIso M N eM eN).hom ≫
      (tilde.functor R).map (ModuleCat.ofHom (TensorProduct.map f.hom g.hom)) := by
  apply tensorFrameGenerator_hom_ext M N eM eN
  exact tildeTensorIso_natural_on_section M N eM eN eM' eN' f g
    (eM.symm 1) (eN.symm 1)

end ArithCoh.Archimedean.RankOneTildeTensorComparison

