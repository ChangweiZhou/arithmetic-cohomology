import FaltingsRROriginalIdealAffineInclusion
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! SOURCE ONLY / UNCOMPILED. The scalar target of the original affine ideal
counit is the original pullback-unit map. All section comparisons below use
actual restriction morphisms, including on a strict common subopen. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Archimedean ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction

private def originalRestrictUnitProjection {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsOpenImmersion f] :
    Scheme.Modules.restrict (SheafOfModules.unit Y.ringCatSheaf) f ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  (Scheme.Modules.restrictFunctorIsoPullback f).hom.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫ (pullbackUnitIso f).hom

private theorem originalRestrictUnitProjection_app {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsOpenImmersion f] (V : X.Opens)
    (s : Γ(Y,f ''ᵁ V)) :
    (originalRestrictUnitProjection f).app V s = (f.appIso V).hom s := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let q := originalRestrictUnitProjection f
  have hu : (Scheme.Modules.restrictAdjunction f).unit.app O ≫
      (Scheme.Modules.pushforward f).map q =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    dsimp only [q,originalRestrictUnitProjection]
    rw [CategoryTheory.Functor.map_comp,← Category.assoc,originalRestrictPullback_unit]
    simpa only [CategoryTheory.Functor.map_id,Category.id_comp] using
      pullbackProjection_unit f (𝟙 O)
  let hV : V ≤ f ⁻¹ᵁ (f ''ᵁ V) := (f.preimage_image_eq V).ge
  have hs := congrArg (fun m => m.app (f ''ᵁ V) s) hu
  have hn := congrArg (fun m => m
    (((Scheme.Modules.restrictAdjunction f).unit.app O).app (f ''ᵁ V) s))
    (q.mapPresheaf.naturality (homOfLE hV).op)
  have hi : (Scheme.Modules.restrict O f).presheaf.map (homOfLE hV).op
      (((Scheme.Modules.restrictAdjunction f).unit.app O).app (f ''ᵁ V) s) = s := by
    change (Y.presheaf.map _ ≫ Y.presheaf.map _) s = s
    rw [← CategoryTheory.Functor.map_comp]
    change Y.presheaf.map (𝟙 _) s = s
    rw [CategoryTheory.Functor.map_id]
    rfl
  dsimp only at hn
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hi] at hn
  change q.app V s = X.presheaf.map (homOfLE hV).op
    (q.app (f ⁻¹ᵁ (f ''ᵁ V))
      (((Scheme.Modules.restrictAdjunction f).unit.app O).app (f ''ᵁ V) s)) at hn
  rw [show q.app (f ⁻¹ᵁ (f ''ᵁ V))
      (((Scheme.Modules.restrictAdjunction f).unit.app O).app (f ''ᵁ V) s) =
      f.app (f ''ᵁ V) s from hs] at hn
  exact hn.trans (congrArg (fun m => m s) (f.appIso_hom' V)).symm

private def originalAffineUnitProjection {Y : Scheme.{0}}
    (U : Y.Opens) (hU : IsAffineOpen U) :
    Scheme.Modules.restrict (Scheme.Modules.restrict (SheafOfModules.unit Y.ringCatSheaf) U.ι) hU.isoSpec.inv ⟶
      SheafOfModules.unit (Spec Γ(Y,U)).ringCatSheaf :=
  (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).inv.app
    (SheafOfModules.unit Y.ringCatSheaf) ≫ originalRestrictUnitProjection hU.fromSpec

private theorem originalAffineUnitProjection_top {Y : Scheme.{0}}
    (U : Y.Opens) (hU : IsAffineOpen U)
    (s : Γ(Scheme.Modules.restrict (Scheme.Modules.restrict (SheafOfModules.unit Y.ringCatSheaf) U.ι)
      hU.isoSpec.inv,⊤)) :
    (originalAffineUnitProjection U hU).app ⊤ s =
      (Scheme.ΓSpecIso Γ(Y,U)).inv
        ((originalAffineSectionsLinearIso (SheafOfModules.unit Y.ringCatSheaf)
          U hU).hom s) := by
  let f := hU.fromSpec
  have ht : (⊤ : (Spec Γ(Y,U)).Opens) ≤ f ⁻¹ᵁ U := by
    simp [f,IsAffineOpen.fromSpec_preimage_self]
  have hf : f.appLE U ⊤ ht = (Scheme.ΓSpecIso Γ(Y,U)).inv := by
    dsimp only [Scheme.Hom.appLE]
    rw [hU.fromSpec_app_self]
    simp only [Category.assoc,← CategoryTheory.Functor.map_comp]
    convert Category.comp_id _ using 2
  have hc := f.appLE_appIso_inv ht
  rw [hf] at hc
  dsimp only [originalAffineUnitProjection,Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [ConcreteCategory.comp_apply]
  erw [originalRestrictUnitProjection_app hU.fromSpec]
  apply (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv).injective
  rw [Iso.hom_inv_id_apply]
  rw [← ConcreteCategory.comp_apply,hc]
  change Y.presheaf.map _ s =
    Y.presheaf.map _ (Y.presheaf.map _ (Y.presheaf.map _ s))
  simp only [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  congr 2

/-- The original affine unit counit has exactly the structural scalar
normalization, as a sheaf map on every open, not merely on an affine basis. -/
theorem originalAffineUnitCounit_scalar {Y : Scheme.{0}}
    (U : Y.Opens) (hU : IsAffineOpen U) :
    (tilde.functor Γ(Y,U)).map
        (originalAffineSectionsLinearIso (SheafOfModules.unit Y.ringCatSheaf) U hU).inv ≫
      (Scheme.Modules.restrict (Scheme.Modules.restrict (SheafOfModules.unit Y.ringCatSheaf) U.ι)
        hU.isoSpec.inv).fromTildeΓ ≫ originalAffineUnitProjection U hU =
      (tildeSelf (R := Γ(Y,U))).hom := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let F := Scheme.Modules.restrict (Scheme.Modules.restrict O U.ι) hU.isoSpec.inv
  let S := originalAffineSectionsLinearIso O U hU
  let q := (tilde.functor Γ(Y,U)).map S.inv ≫ F.fromTildeΓ
  have hq : (tilde.adjunction (R := Γ(Y,U))).homEquiv _ F q = S.inv :=
    ((tilde.adjunction (R := Γ(Y,U))).homEquiv _ F).apply_symm_apply S.inv
  apply ((tilde.adjunction (R := Γ(Y,U))).homEquiv
    (ModuleCat.of Γ(Y,U) Γ(Y,U))
    (SheafOfModules.unit (Spec Γ(Y,U)).ringCatSheaf)).injective
  rw [← Category.assoc,Adjunction.homEquiv_naturality_right]
  change ((tilde.adjunction (R := Γ(Y,U))).homEquiv _ F q) ≫
    (moduleSpecΓFunctor (R := Γ(Y,U))).map (originalAffineUnitProjection U hU) = _
  rw [hq]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (originalAffineUnitProjection U hU).app ⊤ (S.inv z) =
    (Scheme.ΓSpecIso Γ(Y,U)).inv z
  rw [originalAffineUnitProjection_top,Iso.inv_hom_id_apply]

/-- The actual ideal affine comparison intertwines its genuine ideal
inclusion with the literal scalar map. The equality is now available on
an arbitrary common-refinement section. -/
theorem originalIdealAffineTildeIso_inclusion_scalar
    {X Y : Scheme.{0}} (i : X ⟶ Y)
    [(immersionIdealSheaf i).IsQuasicoherent]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    (originalIdealAffineTildeIso i U hU).inv ≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app
        (immersionIdealSheaf i) ≫
      (Scheme.Modules.pullback hU.fromSpec).map (immersionIdealInclusion i) ≫
      (pullbackUnitIso hU.fromSpec).hom =
    (tilde.functor Γ(Y,U)).map
      (ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype) ≫
      (tildeSelf (R := Γ(Y,U))).hom := by
  let I := immersionIdealSheaf i
  let O := SheafOfModules.unit Y.ringCatSheaf
  let RF := Scheme.Modules.restrictFunctor U.ι ⋙
    Scheme.Modules.restrictFunctor hU.isoSpec.inv
  let RI := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I
  let RO := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app O
  have hn := (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.naturality
    (immersionIdealInclusion i)
  have hR := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).hom.naturality
    (immersionIdealInclusion i)
  have hs := congrArg (fun m => m ≫ originalAffineUnitProjection U hU)
    (originalIdealAffineTildeIso_inclusion_counit i U hU)
  beta_reduce at hs
  simp only [Category.assoc] at hs
  rw [originalAffineUnitCounit_scalar] at hs
  dsimp only [originalAffineUnitProjection] at hs
  have hc : RI.hom ≫ RF.map (immersionIdealInclusion i) ≫ RO.inv =
      (Scheme.Modules.restrictFunctor hU.fromSpec).map (immersionIdealInclusion i) := by
    dsimp only [RI, RF, RO, O, Iso.app_hom, Iso.app_inv]
    rw [← Category.assoc, ← hR]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    try rfl
  change (originalIdealAffineTildeIso i U hU).inv ≫
      RI.hom ≫ RF.map (immersionIdealInclusion i) ≫ RO.inv ≫
      originalRestrictUnitProjection hU.fromSpec = _ at hs
  rw [reassoc_of% hc] at hs
  dsimp only [originalRestrictUnitProjection] at hs
  rw [reassoc_of% hn] at hs
  exact hs

end ArithCoh.Faltings.RiemannRochConstruction
