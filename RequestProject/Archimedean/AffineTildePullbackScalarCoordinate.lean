import RequestProject.Archimedean.AffineTildePullbackUnitNormalization
import RequestProject.RelativeCanonical.OriginalFreeFramePullbackUnit
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Actual affine pullback normalization on scalar coordinates

The scalar action is the one induced by the displayed ring morphism. The
unit square is proved from the actual adjunctions and the actual map on
structure sheaves. Naturality then gives every module-valued coordinate.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.RelativeCanonical

variable {T B : CommRingCat.{0}} (β : T ⟶ B)

/-- The canonical multiplication `B ⊗[T] T ≃ B`, using the action induced by `β`. -/
def affineScalarTensorIso :
    (ModuleCat.extendScalars β.hom).obj (ModuleCat.of T T) ≅ ModuleCat.of B B := by
  letI := β.hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid T B B).toModuleIso

/-- The tensor comparison is literal multiplication with the image under `β`. -/
@[simp]
theorem affineScalarTensorIso_hom_tmul (b : B) (t : T) :
    (affineScalarTensorIso β).hom (b ⊗ₜ[T,β.hom] t) = b * β t := by
  letI := β.hom.toAlgebra
  change β t * b = b * β t
  exact mul_comm _ _

/-- The extension-of-scalars unit followed by the scalar comparison is `β`. -/
@[simp]
theorem affineScalarTensorIso_one_tmul (t : T) :
    (affineScalarTensorIso β).hom ((1 : B) ⊗ₜ[T,β.hom] t) = β t := by
  simpa using affineScalarTensorIso_hom_tmul β (1 : B) t

/-- Tilde naturality identifies the scalar comparison under its actual adjunction. -/
private theorem affineScalarTensorIso_tildeHomEquiv :
    (tilde.adjunction (R := B)).homEquiv
      ((ModuleCat.extendScalars β.hom).obj (ModuleCat.of T T))
      (SheafOfModules.unit (Spec B).ringCatSheaf)
      ((tilde.functor B).map (affineScalarTensorIso β).hom) =
    (affineScalarTensorIso β).hom ≫ (tilde.isoTop (ModuleCat.of B B)).hom := by
  rw [Adjunction.homEquiv_apply]
  exact (tilde.toTildeΓNatIso.hom.naturality (affineScalarTensorIso β).hom).symm

/-- The two adjoints have the same scalar sections, by actual structure-sheaf naturality. -/
private theorem affineScalarTensorIso_sections :
    (ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv
      (ModuleCat.of T T) ((moduleSpecΓFunctor (R := B)).obj
        (SheafOfModules.unit (Spec B).ringCatSheaf))
      ((affineScalarTensorIso β).hom ≫ (tilde.isoTop (ModuleCat.of B B)).hom) =
    (tilde.adjunction (R := T)).homEquiv (ModuleCat.of T T)
      ((Scheme.Modules.pushforward (Spec.map β)).obj
        (SheafOfModules.unit (Spec B).ringCatSheaf))
      (SheafOfModules.unitToPushforwardObjUnit (Spec.map β).toRingCatSheafHom) ≫
      (affinePushforwardSectionsNatIso β).hom.app
        (SheafOfModules.unit (Spec B).ringCatSheaf) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change ((ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv _ _
    ((affineScalarTensorIso β).hom ≫ (tilde.isoTop (ModuleCat.of B B)).hom)) t = _
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change (tilde.isoTop (ModuleCat.of B B)).hom
    ((affineScalarTensorIso β).hom ((1 : B) ⊗ₜ[T,β.hom] t)) = _
  rw [affineScalarTensorIso_one_tmul]
  change (algebraMap B Γ(Spec B, ⊤)) (β t) =
    (Spec.map β).appTop ((algebraMap T Γ(Spec T, ⊤)) t)
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality β) t

/-- The unit-object normalization of the actual affine tilde/pullback comparison. -/
theorem affineTildePullbackIso_scalar :
    (affineTildePullbackIso β).hom.app (ModuleCat.of T T) ≫
      (tilde.functor B).map (affineScalarTensorIso β).hom ≫ (tildeSelf (R := B)).hom =
    (Scheme.Modules.pullback (Spec.map β)).map (tildeSelf (R := T)).hom ≫
      (pullbackUnitIso (Spec.map β)).hom := by
  apply ((affineTildePullbackSourceAdjunction β).homEquiv
    (ModuleCat.of T T) (SheafOfModules.unit (Spec B).ringCatSheaf)).injective
  rw [Adjunction.homEquiv_naturality_right]
  simp only [Functor.comp_obj, tilde.functor_obj]
  erw [affineTildePullbackIso_homEquiv β (ModuleCat.of T T)]
  change (affineTildePullbackTargetAdjunction β).homEquiv _ _
      ((tilde.functor B).map (affineScalarTensorIso β).hom ≫ (tildeSelf (R := B)).hom) = _
  simp only [affineTildePullbackTargetAdjunction, affineTildePullbackSourceAdjunction,
    Adjunction.ofNatIsoRight, Adjunction.mkOfHomEquiv_homEquiv,
    Adjunction.comp_homEquiv]
  change (ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv _ _
      ((tilde.adjunction (R := B)).homEquiv _ _
        ((tilde.functor B).map (affineScalarTensorIso β).hom ≫ (tildeSelf (R := B)).hom)) =
    (tilde.adjunction (R := T)).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).homEquiv _ _
        ((Scheme.Modules.pullback (Spec.map β)).map (tildeSelf (R := T)).hom ≫
          (pullbackUnitIso (Spec.map β)).hom)) ≫
      (affinePushforwardSectionsNatIso β).hom.app _
  have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (Spec.map β).toRingCatSheafHom
  change (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).homEquiv
      (SheafOfModules.unit (Spec T).ringCatSheaf)
      (SheafOfModules.unit (Spec B).ringCatSheaf)
      (pullbackUnitIso (Spec.map β)).hom =
    SheafOfModules.unitToPushforwardObjUnit (Spec.map β).toRingCatSheafHom at hu
  simp only [tildeSelf, Iso.refl_hom]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, hu]
  rw [affineScalarTensorIso_tildeHomEquiv]
  exact affineScalarTensorIso_sections β

/-- Any actual linear scalar coordinate commutes with actual affine pullback. -/
theorem affineTildePullbackIso_scalarCoordinate (M : ModuleCat.{0} T)
    (q : M →ₗ[T] T) :
    (affineTildePullbackIso β).hom.app M ≫
      (tilde.functor B).map
        ((ModuleCat.extendScalars β.hom).map (ModuleCat.ofHom q) ≫
          (affineScalarTensorIso β).hom) ≫ (tildeSelf (R := B)).hom =
    (Scheme.Modules.pullback (Spec.map β)).map
        ((tilde.functor T).map (ModuleCat.ofHom q) ≫ (tildeSelf (R := T)).hom) ≫
      (pullbackUnitIso (Spec.map β)).hom := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  have hn :
      (Scheme.Modules.pullback (Spec.map β)).map
          ((tilde.functor T).map (ModuleCat.ofHom q)) ≫
        (affineTildePullbackIso β).hom.app (ModuleCat.of T T) =
      (affineTildePullbackIso β).hom.app M ≫
        (tilde.functor B).map
          ((ModuleCat.extendScalars β.hom).map (ModuleCat.ofHom q)) :=
    (affineTildePullbackIso β).hom.naturality (ModuleCat.ofHom q)
  rw [← Category.assoc, ← hn]
  simp only [Category.assoc]
  rw [affineTildePullbackIso_scalar]

/-- The same coordinate square for a bundled module morphism. -/
theorem affineTildePullbackIso_scalarCoordinateHom (M : ModuleCat.{0} T)
    (r : M ⟶ ModuleCat.of T T) :
    (affineTildePullbackIso β).hom.app M ≫
      (tilde.functor B).map
        ((ModuleCat.extendScalars β.hom).map r ≫ (affineScalarTensorIso β).hom) ≫
      (tildeSelf (R := B)).hom =
    (Scheme.Modules.pullback (Spec.map β)).map
        ((tilde.functor T).map r ≫ (tildeSelf (R := T)).hom) ≫
      (pullbackUnitIso (Spec.map β)).hom :=
  affineTildePullbackIso_scalarCoordinate β M r.hom

end ArithCoh.RelativeCanonical
