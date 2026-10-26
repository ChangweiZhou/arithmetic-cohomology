import RequestProject.RelativeCanonical.ModuleSquareComparison

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The original unit normalization of the canonical module-square mate

SOURCE ONLY, UNCOMPILED. This file adds the other mates triangle to the
original counit normalization. No epimorphism or isomorphism of a mate is
assumed. The second theorem cancels only the explicitly constructed
pullback-square isomorphism, never an adjunction unit.
-/

noncomputable section
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y S B : Scheme.{u}}
  (j : X ⟶ Y) (π : Y ⟶ B) (f : X ⟶ S) (b : S ⟶ B)
  (h : j ≫ π = f ≫ b)

/-- The same canonical mate carries the original π-unit to the original
f-unit followed by the canonical pullback-square map. -/
theorem moduleSquareComparison_unit (M : B.Modules) :
    (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M) ≫
      (moduleSquareComparison j π f b h).app
        ((Scheme.Modules.pullback π).obj M) =
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback b).obj M) ≫
      (Scheme.Modules.pushforward f).map
        ((moduleSquarePullbackIso j π f b h).hom.app M) :=
  CategoryTheory.unit_mateEquiv
    (Scheme.Modules.pullbackPushforwardAdjunction π)
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (moduleSquarePullback j π f b h) M

/-- After the inverse ORIGINAL pullback-square comparison, the unit triangle
is literally the original f-unit. -/
theorem moduleSquareComparison_unit_normalized (M : B.Modules) :
    (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app M) ≫
      (moduleSquareComparison j π f b h).app
        ((Scheme.Modules.pullback π).obj M) ≫
      (Scheme.Modules.pushforward f).map
        ((moduleSquarePullbackIso j π f b h).inv.app M) =
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pullback b).obj M) := by
  rw [← Category.assoc, moduleSquareComparison_unit]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  exact (congrArg
    (fun k : (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback b ⋙ Scheme.Modules.pullback f).obj M) ⟶
      (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback b ⋙ Scheme.Modules.pullback f).obj M) =>
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback b).obj M) ≫ k)
    ((Scheme.Modules.pushforward f).map_id
      ((Scheme.Modules.pullback b ⋙ Scheme.Modules.pullback f).obj M))).trans
    (Category.comp_id
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback b).obj M)))

end ArithCoh.RelativeCanonical
