import RequestProject.RelativeCanonical.LocalFramePullbackUnit
import RequestProject.RelativeCanonical.SectionFrameRestrictionFormula

/-! Literal section formulas for the actual local-frame pullback comparison.
The original generating section maps to one before and after pullback.
Acceptance is recorded separately by source-bound compiler receipts. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical

/-- The categorical unit square evaluates on the original section. -/
theorem localFramePullback_unit_section {X Y T : Scheme.{0}}
    (f : T ⟶ Y) (j : Y ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    (e : F.restrict j ≅ SheafOfModules.unit Y.ringCatSheaf)
    (V : X.Opens) (s : Γ(F, V)) :
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e.hom) ≫
      (pullbackUnitIso f).hom).app ((f ≫ j) ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F).app V s) =
    f.app (j ⁻¹ᵁ V)
      (e.hom.app (j ⁻¹ᵁ V)
        (F.presheaf.map (homOfLE (j.image_preimage_le V)).op s)) := by
  exact congrArg
    (fun q : F ⟶ (Scheme.Modules.pushforward (f ≫ j)).obj
      (SheafOfModules.unit T.ringCatSheaf) => q.app V s)
    (localFramePullback_unit f j F e)

/-- The original generating section has coefficient one on every subopen. -/
theorem sectionFrameRestrictionUnitIso_hom_generator {X : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (s : Γ(F, U))
    (hs : Scheme.Modules.IsFrameOn s U) (V : U.toScheme.Opens) :
    (sectionFrameRestrictionUnitIso F U s hs).hom.app V
      (F.presheaf.map (homOfLE (U.ι_image_le V)).op s) =
      (1 : Γ(U.toScheme, V)) := by
  let e := sectionFrameRestrictionUnitIso F U s hs
  have h := sectionFrameRestrictionUnitIso_inv_apply F U s hs V
    (1 : Γ(U.toScheme, V))
  change e.inv.app V (1 : Γ(U.toScheme, V)) =
    ((U.ι.appIso V).inv (1 : Γ(U.toScheme, V))) •
      F.presheaf.map (homOfLE (U.ι_image_le V)).op s at h
  have h1 : (U.ι.appIso V).inv (1 : Γ(U.toScheme, V)) =
      (1 : Γ(X, U.ι ''ᵁ V)) := (U.ι.appIso V).inv.hom.map_one
  rw [h1, one_smul] at h
  rw [← h]
  exact congrArg
    (fun q : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶
      SheafOfModules.unit U.toScheme.ringCatSheaf =>
        q.val.app (op V) (1 : Γ(U.toScheme, V))) e.inv_hom_id

/-- The actual pulled-back generating section has coefficient one. -/
theorem localFramePullback_unit_generator {X T : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (s : Γ(F, U))
    (hs : Scheme.Modules.IsFrameOn s U) (f : T ⟶ U.toScheme) :
    ((Scheme.Modules.pullbackComp f U.ι).inv.app F ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F ≫
          (sectionFrameRestrictionUnitIso F U s hs).hom) ≫
      (pullbackUnitIso f).hom).app ((f ≫ U.ι) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ U.ι)).unit.app F).app U s) =
      (1 : Γ(T, (f ≫ U.ι) ⁻¹ᵁ U)) := by
  rw [localFramePullback_unit_section,
    sectionFrameRestrictionUnitIso_hom_generator, map_one]

end ArithCoh.RelativeCanonical
