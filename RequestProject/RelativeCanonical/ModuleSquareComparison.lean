import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Mates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The canonical module comparison of an actual commuting scheme square

SOURCE ONLY: this file has not been compiled or accepted.

For `j ≫ π = f ≫ b`, the canonical pullback composition/congruence
isomorphism gives `f* b* ≅ j* π*`. Its mate under the original module
adjunctions is `b* π_* ⟶ f_* j*`. Naturality and the pulled-counit
normalization come from the existing Mathlib mates API. No invertibility
of the mate is assumed or asserted.
-/

noncomputable section
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y S B : Scheme.{u}}
  (j : X ⟶ Y) (π : Y ⟶ B) (f : X ⟶ S) (b : S ⟶ B)
  (h : j ≫ π = f ≫ b)

/-- The original composition and equality comparisons, in the direction
`f* b* ⟶ j* π*`. This is constructed, not supplied as square data. -/
def moduleSquarePullbackIso :
    Scheme.Modules.pullback b ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback j :=
  Scheme.Modules.pullbackComp f b ≪≫
    Scheme.Modules.pullbackCongr h.symm ≪≫
    (Scheme.Modules.pullbackComp j π).symm

/-- The canonical square of actual pullback functors. -/
def moduleSquarePullback :
    TwoSquare (Scheme.Modules.pullback b) (Scheme.Modules.pullback π)
      (Scheme.Modules.pullback f) (Scheme.Modules.pullback j) :=
  TwoSquare.mk _ _ _ _ (moduleSquarePullbackIso j π f b h).hom

/-- The canonical comparison for a commuting square, obtained by the existing
mates equivalence applied to the actual pullback/pushforward adjunctions. -/
def moduleSquareComparison :
    Scheme.Modules.pushforward π ⋙ Scheme.Modules.pullback b ⟶
      Scheme.Modules.pullback j ⋙ Scheme.Modules.pushforward f :=
  (CategoryTheory.mateEquiv
    (Scheme.Modules.pullbackPushforwardAdjunction π)
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (moduleSquarePullback j π f b h)).natTrans

/-- Naturality is that of the actual mate, for every morphism of original
coefficient modules. It therefore applies to the literal cokernel arrows. -/
@[reassoc]
theorem moduleSquareComparison_naturality {F G : Y.Modules} (a : F ⟶ G) :
    (Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward π).map a) ≫
        (moduleSquareComparison j π f b h).app G =
      (moduleSquareComparison j π f b h).app F ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback j).map a) :=
  (moduleSquareComparison j π f b h).naturality a

/-- Adjoint normalization: the adjoint of the comparison is the canonical
pullback-square map followed by the pulled ORIGINAL counit for π. -/
theorem moduleSquareComparison_counit (F : Y.Modules) :
    (Scheme.Modules.pullback f).map ((moduleSquareComparison j π f b h).app F) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app
          ((Scheme.Modules.pullback j).obj F) =
      (moduleSquarePullbackIso j π f b h).hom.app
          ((Scheme.Modules.pushforward π).obj F) ≫
        (Scheme.Modules.pullback j).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app F) :=
  CategoryTheory.mateEquiv_counit
    (Scheme.Modules.pullbackPushforwardAdjunction π)
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (moduleSquarePullback j π f b h) F

/-- The same normalization with all three canonical square maps exposed. -/
theorem moduleSquareComparison_counit_expanded (F : Y.Modules) :
    (Scheme.Modules.pullback f).map ((moduleSquareComparison j π f b h).app F) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app
          ((Scheme.Modules.pullback j).obj F) =
      (Scheme.Modules.pullbackComp f b).hom.app ((Scheme.Modules.pushforward π).obj F) ≫
        (Scheme.Modules.pullbackCongr h.symm).hom.app
          ((Scheme.Modules.pushforward π).obj F) ≫
        (Scheme.Modules.pullbackComp j π).inv.app ((Scheme.Modules.pushforward π).obj F) ≫
        (Scheme.Modules.pullback j).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app F) := by
  simpa only [moduleSquarePullbackIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc] using
      moduleSquareComparison_counit j π f b h F

/-- The comparison is exactly the adjunction image of the canonical chain,
not an independently chosen morphism with the same endpoints. -/
theorem moduleSquareComparison_eq_homEquiv (F : Y.Modules) :
    (moduleSquareComparison j π f b h).app F =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
        ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward π).obj F))
        ((Scheme.Modules.pullback j).obj F)
        ((moduleSquarePullbackIso j π f b h).hom.app
            ((Scheme.Modules.pushforward π).obj F) ≫
          (Scheme.Modules.pullback j).map
            ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app F)) := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward π).obj F))
    ((Scheme.Modules.pullback j).obj F)).symm_apply_eq.mp
      (moduleSquareComparison_counit j π f b h F)

end ArithCoh.RelativeCanonical
