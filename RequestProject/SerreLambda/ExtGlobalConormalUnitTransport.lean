module

public import RequestProject.SerreLambda.PullbackUnitCoherence

/-! The two actual unit identities needed to evaluate the global conormal
chart comparison on an arbitrary ambient open, rather than only on top. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda

universe u

/-- Evaluation of the existing composition-unit identity on an actual open. -/
theorem pullbackUnit_comp_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)).app (g ⁻¹ᵁ U) ≫
      ((Scheme.Modules.pullbackComp f g).hom.app M).app ((f ≫ g) ⁻¹ᵁ U) =
        ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app U := by
  have hc := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback (f ≫ g)).obj M) => k.app U)
    (pullbackUnit_comp_hom f g M)
  simpa only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Category.comp_id, Category.assoc] using hc

/-- The inverse-oriented composition identity on the same actual open.
It avoids cancelling an expanded composite of concrete pullback maps. -/
theorem pullbackUnit_comp_inv_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj M)).app (g ⁻¹ᵁ U) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app U ≫
        ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U) := by
  have hc := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) => k.app U)
    (pullbackUnit_comp_inv f g M)
  simpa only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Category.comp_id, Category.assoc] using hc

/-- Actual pullback and pushforward equality transports preserve the unit.
This applies to the concrete commuting affine-chart triangle. -/
theorem pullbackUnit_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullbackCongr h).hom.app M) ≫
      (Scheme.Modules.pushforwardCongr h).hom.app ((Scheme.Modules.pullback g).obj M) =
        (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M := by
  cases h
  have hp : (Scheme.Modules.pushforwardCongr (rfl : f = f)).hom.app
      ((Scheme.Modules.pullback f).obj M) = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app]
    rfl
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, CategoryTheory.Functor.map_id, hp, Category.comp_id]
  exact Category.comp_id ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)

end ArithCoh.SerreLambda
