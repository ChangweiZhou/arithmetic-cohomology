import RequestProject.Archimedean.OriginalLocalCoordinateSquareUnit

/-! The complete canonical pullback square evaluated on an actual local
section, before any affine or tensor coordinate specialization. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {X Y T Z : Scheme.{u}} (i : X ⟶ Y) (g : T ⟶ X)
  (f : T ⟶ Z) (j : Z ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion j]
  (h : g ≫ i = f ≫ j) (M : Y.Modules) (N : Z.Modules) (P : T.Modules)
  (e : M.restrict j ≅ N) (a : (Scheme.Modules.pullback f).obj N ≅ P)

theorem originalLocalCoordinateSquare_unit_section (V : Y.Opens) (s : Γ(M, V)) :
    P.presheaf.map (eqToHom
      (show (f ≫ j) ⁻¹ᵁ V = (g ≫ i) ⁻¹ᵁ V from h ▸ rfl)).op
      ((originalLocalPullbackSquareIso i g f j h M N P e a).hom.app (g ⁻¹ᵁ (i ⁻¹ᵁ V))
        (((Scheme.Modules.pullback i).obj M).presheaf.map
          (homOfLE (g.image_preimage_le (i ⁻¹ᵁ V))).op
          (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app V s))) =
      a.hom.app (f ⁻¹ᵁ (j ⁻¹ᵁ V))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app (j ⁻¹ᵁ V)
          (e.hom.app (j ⁻¹ᵁ V)
            (M.presheaf.map (homOfLE (j.image_preimage_le V)).op s))) := by
  have hs := originalLocalCoordinateSquare_unit i g f j h M N P e a
  rw [Adjunction.homEquiv_unit] at hs
  have hv := congrArg
    (fun q : M ⟶ (Scheme.Modules.pushforward (f ≫ j)).obj P => q.app V s) hs
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.restrictAdjunction_unit_app_app,
    ConcreteCategory.id_apply] using hv

end ArithCoh.Archimedean
