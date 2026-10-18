import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Unit normalization for an original local module comparison followed by
an actual pullback map. The two maps are arbitrary; their unit square follows
from the canonical composition and restriction adjunctions. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {X Y T : Scheme.{u}} (f : T ⟶ Y) (j : Y ⟶ X)
  [IsOpenImmersion j] (F : X.Modules) (N : Y.Modules) (P : T.Modules)
  (e : F.restrict j ⟶ N) (h : (Scheme.Modules.pullback f).obj N ⟶ P)

theorem originalLocalPullback_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F ≫
      (Scheme.Modules.pushforward (f ≫ j)).map
        ((Scheme.Modules.pullbackComp f j).inv.app F ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e) ≫ h) =
    (Scheme.Modules.restrictAdjunction j).unit.app F ≫
      (Scheme.Modules.pushforward j).map
        (e ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ h) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app P := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e
  let b := (Scheme.Modules.pullback f).map a ≫ h
  have hf :
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback j).obj F) ≫
        (Scheme.Modules.pushforward f).map b =
      a ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ h := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map a ≫ h) = _
    exact Adjunction.homEquiv_naturality_left _ _ _
  change _ ≫ (Scheme.Modules.pushforward (f ≫ j)).map
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫ b) = _
  rw [Functor.map_comp, ← Category.assoc, originalPullbackComp_unit]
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
    originalRestrictPullback_unit_inv]

end ArithCoh.Archimedean
