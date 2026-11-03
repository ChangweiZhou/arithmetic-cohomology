import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! The original pullback unit followed by actual open restriction is the
unit for the composite geometric map. This is the source-chart leg needed
to evaluate the original global conormal differential in affine coordinates. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {X Y T : Scheme.{u}} (i : X ⟶ Y) (g : T ⟶ X)
  [IsOpenImmersion g] (M : Y.Modules) (P : T.Modules)
  (k : (Scheme.Modules.pullback (g ≫ i)).obj M ⟶ P)

theorem originalRestrictAfterPullback_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫
      (Scheme.Modules.pushforward i).map
        ((Scheme.Modules.restrictAdjunction g).unit.app
            ((Scheme.Modules.pullback i).obj M) ≫
          (Scheme.Modules.pushforward g).map
            ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app
                ((Scheme.Modules.pullback i).obj M) ≫
              (Scheme.Modules.pullbackComp g i).hom.app M ≫ k)) ≫
      (Scheme.Modules.pushforwardComp g i).hom.app P =
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M ≫
      (Scheme.Modules.pushforward (g ≫ i)).map k := by
  let N := (Scheme.Modules.pullback i).obj M
  let a := (Scheme.Modules.restrictFunctorIsoPullback g).hom.app N
  let b := (Scheme.Modules.pullbackComp g i).hom.app M ≫ k
  have hg : (Scheme.Modules.restrictAdjunction g).unit.app N ≫
      (Scheme.Modules.pushforward g).map (a ≫ b) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N ≫
        (Scheme.Modules.pushforward g).map b := by
    rw [Functor.map_comp, ← Category.assoc, originalRestrictPullback_unit]
  change (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫
    (Scheme.Modules.pushforward i).map
      ((Scheme.Modules.restrictAdjunction g).unit.app N ≫
        (Scheme.Modules.pushforward g).map (a ≫ b)) ≫ _ = _
  rw [hg]
  simp only [Functor.map_comp, Category.assoc]
  have hn := (Scheme.Modules.pushforwardComp g i).hom.naturality b
  simp only [Functor.comp_map] at hn
  rw [hn]
  have hc := congrArg
    (fun z => z ≫ (Scheme.Modules.pushforward (g ≫ i)).map b)
    (originalPullbackComp_unit g i M)
  calc
    _ = ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M ≫
        (Scheme.Modules.pushforward (g ≫ i)).map
          ((Scheme.Modules.pullbackComp g i).inv.app M)) ≫
        (Scheme.Modules.pushforward (g ≫ i)).map b := by
      simpa only [N, Functor.comp_obj, Category.assoc] using hc.symm
    _ = _ := by
      rw [Category.assoc, ← Functor.map_comp]
      dsimp only [b]
      rw [← Category.assoc, (Scheme.Modules.pullbackComp g i).inv_hom_id_app,
        Category.id_comp]

end ArithCoh.Archimedean
