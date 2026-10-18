import RequestProject.RelativeCanonical.OriginalFreeFramePullbackUnit
import RequestProject.RelativeCanonical.OriginalRestrictionFrameCoordinates
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Normalize a pulled-back original chart projection through the actual
restriction and pullback-composition isomorphisms. -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (U : Y.Opens) (a : X ⟶ U.toScheme) (M : Y.Modules)

/-- The actual coordinate projection on a pullback factoring through an
original chart.  Its definition uses only the canonical comparison maps. -/
def pullbackRestrictedProjection
    (q : M.restrict U.ι ⟶ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (Scheme.Modules.pullback (a ≫ U.ι)).obj M ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (Scheme.Modules.pullbackComp a U.ι).inv.app M ≫
    (Scheme.Modules.pullback a).map
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app M ≫ q) ≫
    (pullbackUnitIso a).hom

/-- The projection above acts on the original adjunction-unit section by
the literal original restriction followed by the literal scalar pullback. -/
theorem pullbackRestrictedProjection_unit
    (q : M.restrict U.ι ⟶ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ U.ι)).unit.app M ≫
      (Scheme.Modules.pushforward (a ≫ U.ι)).map
        (pullbackRestrictedProjection U a M q) =
    (Scheme.Modules.restrictAdjunction U.ι).unit.app M ≫
      (Scheme.Modules.pushforward U.ι).map
        (q ≫ SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp a U.ι).hom.app (SheafOfModules.unit X.ringCatSheaf) := by
  let r := (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app M ≫ q
  let v := (Scheme.Modules.pullback a).map r ≫ (pullbackUnitIso a).hom
  have hn :
      (Scheme.Modules.pushforwardComp a U.ι).hom.app
          ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback U.ι).obj M)) ≫
        (Scheme.Modules.pushforward (a ≫ U.ι)).map v =
      (Scheme.Modules.pushforward U.ι).map ((Scheme.Modules.pushforward a).map v) ≫
        (Scheme.Modules.pushforwardComp a U.ι).hom.app
          (SheafOfModules.unit X.ringCatSheaf) :=
    ((Scheme.Modules.pushforwardComp a U.ι).hom.naturality v).symm
  have hv := pullbackProjection_unit a r
  change (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
      ((Scheme.Modules.pullback U.ι).obj M) ≫
    (Scheme.Modules.pushforward a).map v =
      r ≫ SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom at hv
  change (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ U.ι)).unit.app M ≫
    (Scheme.Modules.pushforward (a ≫ U.ι)).map
      ((Scheme.Modules.pullbackComp a U.ι).inv.app M ≫ v) = _
  calc
    _ = (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M ≫
        (Scheme.Modules.pushforward U.ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
            ((Scheme.Modules.pullback U.ι).obj M)) ≫
        (Scheme.Modules.pushforwardComp a U.ι).hom.app
          ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback U.ι).obj M)) ≫
        (Scheme.Modules.pushforward (a ≫ U.ι)).map v := by
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
        congrArg (fun z => z ≫ (Scheme.Modules.pushforward (a ≫ U.ι)).map v)
          (ArithCoh.Archimedean.originalPullbackComp_unit a U.ι M)
    _ = (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M ≫
        (Scheme.Modules.pushforward U.ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
            ((Scheme.Modules.pullback U.ι).obj M) ≫
            (Scheme.Modules.pushforward a).map v) ≫
        (Scheme.Modules.pushforwardComp a U.ι).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [hn]
    _ = (Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M ≫
        (Scheme.Modules.pushforward U.ι).map
          (r ≫ SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp a U.ι).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by rw [hv]
    _ = _ := by
      simpa only [r, CategoryTheory.Functor.map_comp, Category.assoc] using
        congrArg
          (fun z => z ≫ (Scheme.Modules.pushforward U.ι).map
            (q ≫ SheafOfModules.unitToPushforwardObjUnit a.toRingCatSheafHom) ≫
            (Scheme.Modules.pushforwardComp a U.ι).hom.app
              (SheafOfModules.unit X.ringCatSheaf))
          (ArithCoh.Archimedean.originalRestrictPullback_unit_inv U.ι M)

end ArithCoh.RelativeCanonical
