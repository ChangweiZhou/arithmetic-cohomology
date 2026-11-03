import RequestProject.Archimedean.OriginalLocalPullbackSquareUnit
import RequestProject.Archimedean.OriginalRestrictAfterPullbackUnit

/-! The complete local coordinate unit calculation for an actual commuting
geometric square, proved before specializing the original affine charts. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {X Y T Z : Scheme.{u}} (i : X ⟶ Y) (g : T ⟶ X)
  (f : T ⟶ Z) (j : Z ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion j]
  (h : g ≫ i = f ≫ j) (M : Y.Modules) (N : Z.Modules) (P : T.Modules)
  (e : M.restrict j ≅ N) (a : (Scheme.Modules.pullback f).obj N ≅ P)

def originalLocalPullbackSquareIso :
    ((Scheme.Modules.pullback i).obj M).restrict g ≅ P :=
  (Scheme.Modules.restrictFunctorIsoPullback g).app ((Scheme.Modules.pullback i).obj M) ≪≫
    (Scheme.Modules.pullbackComp g i).app M ≪≫
    (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp f j).symm.app M ≪≫
    (Scheme.Modules.pullback f).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app M ≪≫ e) ≪≫ a

theorem originalLocalCoordinateSquare_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫
      (Scheme.Modules.pushforward i).map
        ((Scheme.Modules.restrictAdjunction g).unit.app
            ((Scheme.Modules.pullback i).obj M) ≫
          (Scheme.Modules.pushforward g).map
            (originalLocalPullbackSquareIso i g f j h M N P e a).hom) ≫
      (Scheme.Modules.pushforwardComp g i).hom.app P ≫
      (Scheme.Modules.pushforwardCongr h).hom.app P =
    (Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        (e.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ a.hom) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app P := by
  let K : (Scheme.Modules.pullback (g ≫ i)).obj M ⟶ P :=
    (Scheme.Modules.pullbackCongr h).hom.app M ≫
      (Scheme.Modules.pullbackComp f j).inv.app M ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ e.hom) ≫ a.hom
  have hs := originalRestrictAfterPullback_unit i g M P K
  have ht := congrArg (fun z => z ≫ (Scheme.Modules.pushforwardCongr h).hom.app P) hs
  calc
    _ = ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M ≫
        (Scheme.Modules.pushforward (g ≫ i)).map K) ≫
        (Scheme.Modules.pushforwardCongr h).hom.app P := by
      simpa only [originalLocalPullbackSquareIso, Iso.trans_hom, Iso.symm_hom,
        Iso.app_hom, Functor.mapIso_hom, Category.assoc] using ht
    _ = _ := by
      simpa only [Category.assoc] using
        originalLocalPullbackSquare_unit (g ≫ i) f j h M N P e.hom a.hom

end ArithCoh.Archimedean
