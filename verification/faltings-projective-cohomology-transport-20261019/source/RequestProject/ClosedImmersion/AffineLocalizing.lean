/-
Copyright (c) 2026. Released under the Apache 2.0 license.
Scoped backport from Mathlib commit 27726143a646b39b10712b9078ce7506744777b4.
Original authors: Andrew Yang, Joël Riou, Christian Merten.
-/
module

public import RequestProject.ClosedImmersion.AffineLocalization
public import Mathlib.AlgebraicGeometry.Restrict

/-! Actual affine module sheaves whose restrictions are module localizations. -/
@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

namespace SheafOfModules
section
variable {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous.{u} F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
noncomputable def pushforwardCompForgetToSheafModuleCat
    (X : Cᵒᵖ) (hX : Limits.IsInitial X) (hX' : Limits.IsInitial (F.op.obj X)) :
    SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.forgetToSheafModuleCat _ X hX ≅
    SheafOfModules.forgetToSheafModuleCat _ _ hX' ⋙
      sheafCompose K (ModuleCat.restrictScalars (φ.val.app _).hom) ⋙
        F.sheafPushforwardContinuous _ J K := by
  refine NatIso.ofComponents (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso ?_) ?_
  · refine NatIso.ofComponents (fun U ↦ ?_) ?_
    · refine (ModuleCat.restrictScalarsComp'App _ _ _ ?_ _).symm ≪≫
        (ModuleCat.restrictScalarsComp _ _).app _
      rw [← RingCat.hom_comp, ← RingCat.hom_comp, φ.val.naturality]
      dsimp
      rw [hX'.hom_ext (hX'.to (Opposite.op (F.obj (Opposite.unop U)))) _]
    · cat_disch
  · cat_disch


end
end SheafOfModules

namespace AlgebraicGeometry
variable {R : CommRingCat.{u}}
instance : (modulesSpecToSheaf (R := R)).Faithful := SpecModulesToSheafFullyFaithful.faithful

instance : (modulesSpecToSheaf (R := R)).Full := SpecModulesToSheafFullyFaithful.full

namespace Scheme.Modules
variable {M : (Spec R).Modules} {U V : (Spec R).Opens}

instance : Module R Γ(M, U) :=
  inferInstanceAs <| Module R ((modulesSpecToSheaf.obj M).val.obj (.op U))

instance : IsScalarTower R Γ(Spec R, U) Γ(M, U) :=
  IsScalarTower.of_compHom R Γ(Spec R, U) Γ(M, U)

lemma smul_Spec_def (r : R) (x : Γ(M, U)) :
    r • x = ((Spec R).presheaf.map U.leTop.op) ((Scheme.ΓSpecIso R).inv r) • x :=
  rfl

@[simp]
lemma map_smul_Spec (hUV : .op V ⟶ .op U) (f : R) (x : Γ(M, V)) :
    M.presheaf.map hUV (f • x) = f • M.presheaf.map hUV x :=
  ((modulesSpecToSheaf.obj M).val.map hUV).hom.map_smul f x

lemma isUnit_algebraMap_end_of_le_basicOpen (f : R) (hf : U ≤ PrimeSpectrum.basicOpen f) :
    IsUnit (algebraMap R (Module.End R Γ(M, U)) f) := by
  rw [Module.End.isUnit_iff]
  have : ⇑((algebraMap R (Module.End ↑R ↑Γ(M, U))) f) =
      algebraMap (Γ(Spec R, U)) (Module.End Γ(Spec R, U) Γ(M, U))
        (((Spec R).presheaf.map (homOfLE hf).op) <| algebraMap R _ f) :=
    rfl
  rw [this, ← Module.End.isUnit_iff]
  exact ((IsLocalization.Away.algebraMap_isUnit _).map _).map _

lemma isSMulRegular_of_le_basicOpen {f : R} (hle : U ≤ PrimeSpectrum.basicOpen f) :
    IsSMulRegular Γ(M, U) f := by
  intro x y hxy
  have := M.isUnit_algebraMap_end_of_le_basicOpen _ hle
  rw [Module.End.isUnit_iff] at this
  exact this.injective hxy

end Scheme.Modules

namespace Scheme.Modules
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

def restrictAppIso (M : Y.Modules) (U : X.Opens) : Γ(M.restrict f, U) ≅ Γ(M, f ''ᵁ U) :=
  Iso.refl _

@[simp]
lemma smul_restrictAppIso_hom_apply (M : Y.Modules) (U : X.Opens)
    (r : Γ(X, U)) (x : Γ(M.restrict f, U)) :
    (M.restrictAppIso f U).hom (r • x) =
      (f.appIso U).inv r • (M.restrictAppIso f U).hom x := rfl

@[reassoc (attr := simp)]
lemma map_restrictAppIso_hom (M : Y.Modules) {U V : X.Opens}
    (hUV : .op V ⟶ .op U) :
    ((M.restrict f).presheaf.map hUV : Γ(M.restrict f, V) ⟶ Γ(M.restrict f, U)) ≫
      ((M.restrictAppIso f U).hom : Γ(M.restrict f, U) ⟶ Γ(M, f ''ᵁ U)) =
      (M.restrictAppIso f V).hom ≫
      M.presheaf.map (.op <| homOfLE <| f.image_mono (leOfHom hUV.unop)) := rfl

@[reassoc (attr := simp)]
lemma restrictAppIso_inv_map (M : Y.Modules) {U V : X.Opens}
    (hUV : .op V ⟶ .op U) :
    (M.restrictAppIso f V).inv ≫ (M.restrict f).presheaf.map hUV =
      M.presheaf.map (.op <| homOfLE <| f.image_mono (leOfHom hUV.unop)) ≫
      (M.restrictAppIso f U).inv := rfl

@[simp]
lemma restrictAppIso_smul_Spec {S : CommRingCat.{u}} {M : (Spec R).Modules}
    (f : R ⟶ S) [IsOpenImmersion (Spec.map f)] {U : (Spec S).Opens}
    (r : R) (x : Γ(M.restrict (Spec.map f), U)) :
    (M.restrictAppIso (Spec.map f) U).hom (f r • x) =
      r • (M.restrictAppIso (Spec.map f) U).hom x := by
  rw [smul_Spec_def, smul_Spec_def]
  simp_rw [smul_restrictAppIso_hom_apply, ← ConcreteCategory.comp_apply, Category.assoc]
  have :
      f ≫ (ΓSpecIso S).inv ≫ (Spec S).presheaf.map U.leTop.op ≫ (Hom.appIso (Spec.map f) U).inv =
        (ΓSpecIso R).inv ≫ (Spec R).presheaf.map (Spec.map f ''ᵁ U).leTop.op := by
    simp [Iso.cancel_iso_inv_left, Hom.app_eq_appLE]
    rfl
  rw [this]
end Scheme.Modules

section IsLocalizing

variable (M : (Spec R).Modules) (f : R) {S : CommRingCat.{u}} (φ : R ⟶ S)

open TopologicalSpace

/-- A sheaf `M` of `R-modules` is localizing if for all `f` in `R`, the restriction map
from `M(⊤)` to `M(D(f))` is localization with respect to `f`. -/
abbrev IsLocalizing (M : TopCat.Sheaf (ModuleCat.{u} R) (Spec R)) : Prop :=
  ∀ f : R, IsLocalizedModule (.powers f) (M.val.map (basicOpen f).leTop.op).hom

theorem isLocalizing_of_iso {M N : TopCat.Sheaf (ModuleCat.{u} R) (Spec R)} (φ : M ≅ N)
    (hM : IsLocalizing M) :
    IsLocalizing N := by
  haveI (V : (Spec R).Opens) : IsIso (φ.inv.val.app (op V)) :=
    inferInstanceAs (IsIso ((((TopCat.Sheaf.forget (ModuleCat.{u} R) (Spec R)).mapIso φ).app
      (op V)).inv))
  intro f
  rw [← IsLocalizedModule.comp_iff_of_bijective_left _ _ <|
    ConcreteCategory.bijective_of_isIso (φ.inv.val.app (op (basicOpen f))), ← ModuleCat.hom_comp,
    φ.inv.val.naturality (basicOpen f).leTop.op, ModuleCat.hom_comp,
    IsLocalizedModule.comp_iff_of_bijective_right _ _ <| ConcreteCategory.bijective_of_isIso _]
  exact hM f

theorem isLocalizing_iff_of_iso {M N : TopCat.Sheaf (ModuleCat.{u} R) (Spec R)} (φ : M ≅ N) :
    IsLocalizing M ↔ IsLocalizing N :=
  ⟨fun h => isLocalizing_of_iso φ h, fun h => isLocalizing_of_iso φ.symm h⟩

theorem isLocalizing_of_isIso_app_top {M N : TopCat.Sheaf (ModuleCat.{u} R) (Spec R)} {φ : M ⟶ N}
    (h : IsIso (φ.val.app (op ⊤))) (hM : IsLocalizing M) (hN : IsLocalizing N) :
    IsIso φ := by
  refine TopCat.Sheaf.isIso_iff_isIso_basis (φ := φ) isBasis_basic_opens (fun f => ?_)
  refine ModuleCat.isIso_of_isLocalizedModule_comp (hM f) ?_
  rw [φ.val.naturality]
  exact IsLocalizedModule.of_linearEquiv_right _ _ (asIso (φ.val.app (op ⊤))).toLinearEquiv

theorem isLocalizing_tilde (M : ModuleCat.{u} R) :
    IsLocalizing (modulesSpecToSheaf.obj (tilde M)) := by
  intro f
  -- We can't rewrite with `tilde.toOpen_res` below, because of def-eq abuse between
  -- `Spec R` and `PrimeSpectrum R`.
  have heq : tilde.toOpen M ⊤ ≫ (modulesSpecToSheaf.obj (tilde M)).val.map (basicOpen f).leTop.op =
      tilde.toOpen M (basicOpen f) :=
    tilde.toOpen_res _ _ _ _
  rw [← IsLocalizedModule.comp_iff_of_bijective_right _ _ <|
    ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤), ← ModuleCat.hom_comp, heq]
  infer_instance

/-- An `𝓞_Spec R` module `M` is isomorphic to `Γ(M)^~` if and only if it is localizing
as a sheaf of `R` modules -/
theorem isIso_fromTildeΓ_iff_isLocalizing (M : (Spec R).Modules) :
    IsIso M.fromTildeΓ ↔ IsLocalizing (modulesSpecToSheaf.obj M) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← isLocalizing_iff_of_iso (modulesSpecToSheaf.mapIso (asIso M.fromTildeΓ))]
    exact isLocalizing_tilde _
  · rw [← isIso_iff_of_reflects_iso _ modulesSpecToSheaf]
    refine isLocalizing_of_isIso_app_top ?_ (isLocalizing_tilde _) h
    rw [← isIso_comp_left_iff (tilde.toOpen ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)) ⊤),
      Scheme.Modules.toOpen_fromTildeΓ_app]
    simpa using IsIso.id _

noncomputable def Scheme.Modules.sheafComposePushforwardComp {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    sheafCompose (Opens.grothendieckTopology (Spec S))
      (ModuleCat.restrictScalars (Spec.map φ).appTop.hom) ⋙
      TopCat.Sheaf.pushforward _ (Spec.map φ).base ⋙
      sheafCompose _ (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom) ≅
    sheafCompose _ (ModuleCat.restrictScalars (Scheme.ΓSpecIso S).inv.hom) ⋙
      TopCat.Sheaf.pushforward _ (Spec.map φ).base ⋙
      sheafCompose _ (ModuleCat.restrictScalars φ.hom) := by
  refine NatIso.ofComponents (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso ?_) ?_
  · refine NatIso.ofComponents (fun U ↦ ?_) ?_
    · refine (ModuleCat.restrictScalarsComp'App _ _ _ ?_ _).symm ≪≫
        (ModuleCat.restrictScalarsComp φ.hom ((Scheme.ΓSpecIso S).inv).hom).app _
      rw [← CommRingCat.hom_comp, Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp]
    · cat_disch
  · cat_disch

/-- `Scheme.Modules.pushforward` and `modulesSpecToSheaf` commute -/
def pushforwardCompModulesSpecToSheafIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ modulesSpecToSheaf ≅
      modulesSpecToSheaf ⋙ TopCat.Sheaf.pushforward (ModuleCat.{u} S) (Spec.map φ).base ⋙
      sheafCompose _ (ModuleCat.restrictScalars φ.hom) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (SheafOfModules.pushforwardCompForgetToSheafModuleCat _ _ _
    (initialOpOfTerminal isTerminalTop)) _ ≪≫ Functor.associator _ _ _ ≪≫
    (Functor.isoWhiskerLeft _ (Functor.associator _ _ _)) ≪≫
    Functor.isoWhiskerLeft _ (Scheme.Modules.sheafComposePushforwardComp φ) ≪≫
    (Functor.associator _ _ _).symm

open scoped ModuleCat.Algebra in
theorem isLocalizing_pushforward_of_isLocalizing {M : (Spec S).Modules}
    (h : IsLocalizing (modulesSpecToSheaf.obj M)) :
    IsLocalizing (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M)) := by
  rw [← Functor.comp_obj,
  isLocalizing_iff_of_iso ((pushforwardCompModulesSpecToSheafIso φ).app M)]
  have : CommRing ((Spec S).ringCatSheaf.val.obj ((Opens.map (Spec.map φ).base).op.obj (op ⊤))) :=
    inferInstanceAs (CommRing Γ(Spec S, ⊤))
  algebraize [φ.hom]
  exact fun f => IsLocalizedModule.restrictScalars_powers f _ (h := h (φ f))

/- TODO: Once `IsIso M.fromTildeΓ` is shown to be equivalent to `M` being quasicoherent, use
this to show that quasicoherent sheaves pushforward to quasicoherent sheaves for affine morphisms -/
theorem isIso_fromTildeΓ_pushforward (M : (Spec S).Modules) [h : IsIso M.fromTildeΓ] :
    IsIso ((Scheme.Modules.pushforward (Spec.map φ)).obj M).fromTildeΓ := by
  simp_all only [isIso_fromTildeΓ_iff_isLocalizing]
  exact isLocalizing_pushforward_of_isLocalizing φ h

end IsLocalizing


end AlgebraicGeometry
