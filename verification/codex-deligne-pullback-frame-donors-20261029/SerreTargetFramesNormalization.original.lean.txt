module

public import RequestProject.SerreLambda.ExtOverFrameGenerator
public import RequestProject.SerreLambda.ExtGlobalConormalChartUnitCore
public import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition
public import RequestProject.RelativeCanonical.LineCoordinates

/-! Small literal unit-generator consumers for the actual target frames. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.Geom

/-- The actual one-summand free comparison has its original unit injection. -/
theorem serreFreeOneIso_inv (S : Scheme.{0}) :
    (freeOneIso S.ringCatSheaf).inv =
      SheafOfModules.ιFree (R := S.ringCatSheaf) (0 : Fin 1) := by
  let F := fun _ : Fin 1 => SheafOfModules.unit S.ringCatSheaf
  have h := IsColimit.comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit (Discrete.functor F)) (colimitCoconeOfUnique F).isColimit
    (Discrete.mk (0 : Fin 1))
  change (𝟙 (SheafOfModules.unit S.ringCatSheaf)) ≫
    (freeOneIso S.ringCatSheaf).inv = SheafOfModules.ιFree (0 : Fin 1) at h
  simpa only [Category.id_comp] using h

/-- The previously proved finite-free generator normalization, specialized
to the actual rank-one restriction frame and its original unit. -/
theorem serreLineCoordinates_generator {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens}
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U))
    (h : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme, ⊤))) :
    (lineCoordinatesOfRestrictionIso t).e U le_rfl s = 1 := by
  have hf : (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm).hom.app ⊤
      (F.presheaf.map (eqToHom U.ι_image_top).op s) =
        (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) (0 : Fin 1)).val.app
          (op ⊤) (1 : Γ(U.toScheme, ⊤)) := by
    change Scheme.Modules.Hom.app (X := U.toScheme)
      (freeOneIso U.toScheme.ringCatSheaf).inv ⊤
      (t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s)) = _
    rw [h, serreFreeOneIso_inv]
    rfl
  have hg := moduleRankFrameOfRestrictionIso_generator
    (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm) (0 : Fin 1) s hf
  change (moduleRankFrameOfRestrictionIso
    (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm)).e U le_rfl s 0 = 1
  exact (congrFun hg 0).trans (Pi.single_eq_same _ _)

/-- The unit of pullback along an actual open inclusion, followed by the
canonical restriction comparison, is the original top-section transport. -/
@[reassoc]
theorem serreOpenPullbackUnit_originalSections_inv {X : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app U ≫
      ((Scheme.Modules.pullback U.ι).obj F).presheaf.map
        (eqToHom U.ι_preimage_self.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F).app ⊤ =
    F.presheaf.map (eqToHom U.ι_image_top).op := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F
  have hu := congrArg (fun k : F ⟶ (Scheme.Modules.pushforward U.ι).obj
      ((Scheme.Modules.pullback U.ι).obj F) => k.app U)
    (pullbackUnit_restrict U.ι F)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hu
  rw [← hu]
  simp only [Category.assoc]
  have hn := e.inv.mapPresheaf.naturality (eqToHom U.ι_preimage_self.symm).op
  change ((Scheme.Modules.pullback U.ι).obj F).presheaf.map
      (eqToHom U.ι_preimage_self.symm).op ≫ e.inv.app ⊤ =
    e.inv.app (U.ι ⁻¹ᵁ U) ≫ (F.restrict U.ι).presheaf.map
      (eqToHom U.ι_preimage_self.symm).op at hn
  dsimp only [e, Iso.app_inv] at hn
  have hcancel : e.hom.app (U.ι ⁻¹ᵁ U) ≫ e.inv.app (U.ι ⁻¹ᵁ U) ≫
      (F.restrict U.ι).presheaf.map (eqToHom U.ι_preimage_self.symm).op =
    (F.restrict U.ι).presheaf.map (eqToHom U.ι_preimage_self.symm).op := by
    rw [← Category.assoc, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
      Scheme.Modules.Hom.id_app, Category.id_comp]
  rw [hn]
  change ((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app U ≫
    (e.hom.app (U.ι ⁻¹ᵁ U) ≫ e.inv.app (U.ι ⁻¹ᵁ U) ≫
      (F.restrict U.ι).presheaf.map (eqToHom U.ι_preimage_self.symm).op) = _
  rw [hcancel]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrict_map,
    ← F.presheaf.map_comp]
  exact congrArg F.presheaf.map (Subsingleton.elim _ _)

/-- Literal pullback of an actual structure-module scalar. This equation is
proved on the actual top unit, with no unidentified rank-one rescaling. -/
theorem serrePullbackUnitScalar {S T : Scheme.{0}} (f : S ⟶ T)
    (r : Γ(T, ⊤)) :
    (pullbackUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map (unitGlobalSectionMul T r) ≫
          (pullbackUnitIso f).hom =
      unitGlobalSectionMul S (f.app ⊤ r) := by
  apply unitHom_eq_of_top_one
  change (pullbackUnitIso f).hom.app ⊤
      (((Scheme.Modules.pullback f).map (unitGlobalSectionMul T r)).app ⊤
        ((pullbackUnitIso f).inv.app ⊤ (1 : Γ(S, ⊤)))) = _
  rw [pullbackUnitIso_inv_top_one, pullbackMap_unit_top]
  have hm : Scheme.Modules.Hom.app (X := T) (unitGlobalSectionMul T r) ⊤
      (1 : Γ(T, ⊤)) = r := (unitGlobalSectionMul_top T r 1).trans (mul_one r)
  rw [hm, pullbackUnitIso_unit_top (S := S) (T := T) f r]
  change (f.app ⊤ r : Γ(S, ⊤)) =
    (unitGlobalSectionMul S (f.app ⊤ r)).val.app (op ⊤) (1 : Γ(S, ⊤))
  rw [unitGlobalSectionMul_top]
  exact (mul_one (f.app ⊤ r : Γ(S, ⊤))).symm

/-- The fixed pullback local frame has exactly the original coefficient on
the image of the actual adjunction unit. All equality transports are retained. -/
theorem serrePullbackLocalFrame_unit {X Y : Scheme.{0}} (f : X ⟶ Y)
    (F : Y.Modules) (U : Y.Opens)
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U)) :
    (pullbackLocalFrame f F U t).hom.app ⊤
        (((Scheme.Modules.pullback f).obj F).presheaf.map
          (eqToHom (f ⁻¹ᵁ U).ι_image_top).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s)) =
      (f ∣_ U).app ⊤
        (t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s)) := by
  have hc := pullbackUnit_chartIso_top
    (S := (f ⁻¹ᵁ U).toScheme) (T := U.toScheme) (X := X) (Y := Y)
    f (f ⁻¹ᵁ U).ι (f ∣_ U) U.ι (morphismRestrict_ι f U).symm
    F (SheafOfModules.unit U.toScheme.ringCatSheaf)
    (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)
    t (pullbackUnitIso (f ∣_ U)) U (f ⁻¹ᵁ U).ι_preimage_self U.ι_preimage_self
  rw [serreOpenPullbackUnit_originalSections_inv_assoc
      ((Scheme.Modules.pullback f).obj F) (f ⁻¹ᵁ U),
    serreOpenPullbackUnit_originalSections_inv_assoc F U] at hc
  have hs := ConcreteCategory.congr_hom hc s
  simp only [ConcreteCategory.comp_apply] at hs
  have hu := pullbackUnitIso_unit_top (S := (f ⁻¹ᵁ U).toScheme) (T := U.toScheme)
    (f ∣_ U) (t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s))
  have hs' := hs.trans hu
  simpa only [pullbackLocalFrame, pullbackRestrictionIso, Iso.trans_hom,
    Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using hs'

/-- A literal unit generator remains normalized in the existing coordinates
of the fixed pullback frame. -/
theorem serrePullbackLineCoordinates_generator {X Y : Scheme.{0}} (f : X ⟶ Y)
    (F : Y.Modules) (U : Y.Opens)
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U))
    (hs : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme, ⊤))) :
    (lineCoordinatesOfRestrictionIso (pullbackLocalFrame f F U t)).e
      (f ⁻¹ᵁ U) le_rfl
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s) = 1 := by
  apply serreLineCoordinates_generator
  rw [serrePullbackLocalFrame_unit, hs]
  change (f ∣_ U).app ⊤ (1 : Γ(U.toScheme, ⊤)) =
    (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))
  exact ((f ∣_ U).app ⊤).hom.map_one

end ArithCoh.SerreLambda
