import RequestProject.Archimedean.OriginalPullbackUnitNaturality
import RequestProject.RelativeCanonical.PullbackUnit

/-! The canonical pullback of an original local frame agrees with evaluation
through the actual adjunction unit. This is the categorical comparison needed
to identify the original section inside its geometric point fibre.
Source preparation; no kernel acceptance is asserted yet. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {X Y T : Scheme.{0}} (f : T ⟶ Y) (j : Y ⟶ X)
  [IsOpenImmersion j] (F : X.Modules)
  (e : F.restrict j ≅ SheafOfModules.unit Y.ringCatSheaf)

/-- The local-frame comparison uses the genuine composition and restriction
isomorphisms. Its square with the original pullback unit commutes. -/
theorem localFramePullback_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F ≫
      (Scheme.Modules.pushforward (f ≫ j)).map
        ((Scheme.Modules.pullbackComp f j).inv.app F ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e.hom) ≫
          (pullbackUnitIso f).hom) =
    (Scheme.Modules.restrictAdjunction j).unit.app F ≫
      (Scheme.Modules.pushforward j).map
        (e.hom ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app
        (SheafOfModules.unit T.ringCatSheaf) := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e.hom
  let b := (Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom
  have hf :
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback j).obj F) ≫
        (Scheme.Modules.pushforward f).map b =
      a ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom) = _
    rw [Adjunction.homEquiv_naturality_left]
    congr 1
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  change _ ≫ (Scheme.Modules.pushforward (f ≫ j)).map
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫ b) = _
  rw [Functor.map_comp, ← Category.assoc,
    ArithCoh.Archimedean.originalPullbackComp_unit]
  rw [Category.assoc, Category.assoc,
    ← (Scheme.Modules.pushforwardComp f j).hom.naturality b]
  change _ ≫ (_ ≫ (Scheme.Modules.pushforward j).map
    ((Scheme.Modules.pushforward f).map b) ≫ _) = _
  rw [← Category.assoc
    ((Scheme.Modules.pushforward j).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback j).obj F)))
    ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pushforward f).map b))
    ((Scheme.Modules.pushforwardComp f j).hom.app _),
    ← Functor.map_comp, hf]
  dsimp only [a]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F)
    ((Scheme.Modules.pushforward j).map
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F)),
    ArithCoh.Archimedean.originalRestrictPullback_unit_inv]

end ArithCoh.RelativeCanonical
