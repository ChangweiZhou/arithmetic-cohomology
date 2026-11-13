import RequestProject.RelativeCanonical.OriginalFreeFramePullbackUnit
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {X Y Z : Scheme.{0}}

/-- The canonical unit comparison is compatible with composite pullback. -/
theorem originalPullbackUnitIso_comp (p : X ⟶ Y) (q : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp p q).hom.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (pullbackUnitIso (p ≫ q)).hom =
    (Scheme.Modules.pullback p).map (pullbackUnitIso q).hom ≫
      (pullbackUnitIso p).hom := by
  let U := SheafOfModules.unit Z.ringCatSheaf
  let v := (Scheme.Modules.pullback p).map (pullbackUnitIso q).hom ≫
    (pullbackUnitIso p).hom
  have hn := ((Scheme.Modules.pushforwardComp p q).hom.naturality v).symm
  have hp := pullbackProjection_unit p (pullbackUnitIso q).hom
  have hq := pullbackProjection_unit q (𝟙 U)
  have hpq := pullbackProjection_unit (p ≫ q) (𝟙 U)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hq hpq
  apply ((Scheme.Modules.pullbackComp p q).app U).eq_inv_comp.mp
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).homEquiv _ _).injective
  change (Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app U ≫
      (Scheme.Modules.pushforward (p ≫ q)).map (pullbackUnitIso (p ≫ q)).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app U ≫
      (Scheme.Modules.pushforward (p ≫ q)).map
        ((Scheme.Modules.pullbackComp p q).inv.app U ≫ v)
  rw [hpq]
  symm
  calc
    _ = (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app U ≫
        (Scheme.Modules.pushforward q).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((Scheme.Modules.pullback q).obj U)) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj U)) ≫
        (Scheme.Modules.pushforward (p ≫ q)).map v := by
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
        congrArg (fun z => z ≫ (Scheme.Modules.pushforward (p ≫ q)).map v)
          (originalPullbackComp_unit p q U)
    _ = (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app U ≫
        (Scheme.Modules.pushforward q).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((Scheme.Modules.pullback q).obj U) ≫
            (Scheme.Modules.pushforward p).map v) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [hn] <;> simp only [CategoryTheory.Functor.comp_map]
    _ = (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app U ≫
        (Scheme.Modules.pushforward q).map
          ((pullbackUnitIso q).hom ≫
            SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by rw [hp]
    _ = SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward q).map
          (SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← Category.assoc, hq]
    _ = _ := by
      apply Scheme.Modules.hom_ext
      intro V
      rfl


end ArithCoh.Archimedean.ThetaFamily
