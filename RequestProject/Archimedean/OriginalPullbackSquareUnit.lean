import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! The actual pullback unit is compatible with equality of geometric maps.
This is the remaining equality leg of the original affine chart square. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}}

theorem originalPushforwardCongr_refl (f : X ⟶ Y) (M : X.Modules) :
    (Scheme.Modules.pushforwardCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  change M.presheaf.map (𝟙 (Opposite.op (f ⁻¹ᵁ U))) = 𝟙 _
  exact M.presheaf.map_id _

theorem originalPullbackCongr_unit (f g : X ⟶ Y) (h : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullbackCongr h).hom.app M) ≫
      (Scheme.Modules.pushforwardCongr h).hom.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, originalPushforwardCongr_refl, Category.comp_id]
  rw [(Scheme.Modules.pushforward f).map_id]
  exact Category.comp_id _

end ArithCoh.Archimedean
