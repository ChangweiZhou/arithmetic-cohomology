import RequestProject.Archimedean.OriginalLocalPullbackUnit
import RequestProject.Archimedean.OriginalPullbackSquareUnit

/-! Equality of geometric maps in the local pullback unit formula. The proof
is reduced before instantiating the original affine structural square. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {X Y T : Scheme.{u}} (q : T ⟶ X) (f : T ⟶ Y) (j : Y ⟶ X)
  [IsOpenImmersion j] (h : q = f ≫ j)
  (M : X.Modules) (N : Y.Modules) (P : T.Modules)
  (e : M.restrict j ⟶ N) (a : (Scheme.Modules.pullback f).obj N ⟶ P)

theorem originalLocalPullbackSquare_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M ≫
      (Scheme.Modules.pushforward q).map
        ((Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullbackComp f j).inv.app M ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ e) ≫ a) ≫
      (Scheme.Modules.pushforwardCongr h).hom.app P =
    (Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        (e ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ a) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app P := by
  subst q
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, originalPushforwardCongr_refl,
    Category.comp_id]
  exact originalLocalPullback_unit f j M N P e a

end ArithCoh.Archimedean
