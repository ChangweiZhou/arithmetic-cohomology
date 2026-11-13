import RequestProject.RelativeCanonical.ModuleSquareComparison

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The second mate of the original canonical module comparison

SOURCE ONLY, UNCOMPILED, NOT ACCEPTED. The pullback-square map is the one
in the accepted ModuleSquareComparison source. Its conjugate is computed
using the original composition and equality isomorphisms. No square map
or mate is supplied as an extra hypothesis.
-/

noncomputable section
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y Z S B : Scheme.{u}}

/-- The forward pullback composition map is conjugate to the inverse
original pushforward composition map. This is the inverse direction of
the pinned Mathlib theorem, derived by cancellation of that genuine iso. -/
theorem conjugateEquiv_pullbackComp_hom (a : X ⟶ Y) (b : Y ⟶ Z) :
    CategoryTheory.conjugateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b))
      ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
        (Scheme.Modules.pullbackPushforwardAdjunction a))
      (Scheme.Modules.pullbackComp a b).hom =
    (Scheme.Modules.pushforwardComp a b).inv := by
  apply (cancel_mono (Scheme.Modules.pushforwardComp a b).hom).1
  calc
    _ = 𝟙 _ := by
      rw [← Scheme.Modules.conjugateEquiv_pullbackComp_inv,
        CategoryTheory.conjugateEquiv_comp]
      simp only [Iso.inv_hom_id, CategoryTheory.conjugateEquiv_id]
    _ = _ := by simp only [Iso.inv_hom_id]

/-- Equality transport is retained on both sides. Only after induction on
the given equality do the actual congruence maps reduce to identities. -/
theorem conjugateEquiv_pullbackCongr_inv {a b : X ⟶ Y} (h : a = b) :
    CategoryTheory.conjugateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction a)
      (Scheme.Modules.pullbackPushforwardAdjunction b)
      (Scheme.Modules.pullbackCongr h).inv =
    (Scheme.Modules.pushforwardCongr h).hom := by
  cases h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv,
    CategoryTheory.conjugateEquiv_id]
  ext M U
  simp

variable (j : X ⟶ Y) (π : Y ⟶ B) (f : X ⟶ S) (b : S ⟶ B)
  (h : j ≫ π = f ≫ b)

/-- The actual covariant square, retaining the given equality transport. -/
def moduleSquarePushforwardIso :
    Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward π ≅
      Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward b :=
  Scheme.Modules.pushforwardComp j π ≪≫
    Scheme.Modules.pushforwardCongr h ≪≫
    (Scheme.Modules.pushforwardComp f b).symm

/-- The original pullback square and the original pushforward square are
conjugate under the two composite original adjunctions. -/
theorem moduleSquarePullbackIso_conjugate :
    CategoryTheory.conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction π).comp
        (Scheme.Modules.pullbackPushforwardAdjunction j))
      ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      (moduleSquarePullbackIso j π f b h).hom =
    (moduleSquarePushforwardIso j π f b h).hom := by
  change CategoryTheory.conjugateEquiv _ _
    ((Scheme.Modules.pullbackComp f b).hom ≫
      (Scheme.Modules.pullbackCongr h).inv ≫
      (Scheme.Modules.pullbackComp j π).inv) = _
  calc
    _ =
        CategoryTheory.conjugateEquiv
          ((Scheme.Modules.pullbackPushforwardAdjunction π).comp
            (Scheme.Modules.pullbackPushforwardAdjunction j))
          (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ π))
          (Scheme.Modules.pullbackComp j π).inv ≫
        CategoryTheory.conjugateEquiv
          (Scheme.Modules.pullbackPushforwardAdjunction (j ≫ π))
          (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ b))
          (Scheme.Modules.pullbackCongr h).inv ≫
        CategoryTheory.conjugateEquiv
          (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ b))
          ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
            (Scheme.Modules.pullbackPushforwardAdjunction f))
          (Scheme.Modules.pullbackComp f b).hom := by
      simp only [CategoryTheory.conjugateEquiv_comp, Category.assoc]
    _ = _ := by
      rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv,
        conjugateEquiv_pullbackCongr_inv, conjugateEquiv_pullbackComp_hom]
      rfl

/-- Taking the second mate of the SAME canonical module comparison gives
exactly the original covariant square, without an invertibility premise. -/
theorem moduleSquareComparison_secondMate :
    CategoryTheory.mateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction b)
      (moduleSquareComparison j π f b h) =
    (moduleSquarePushforwardIso j π f b h).hom := by
  change CategoryTheory.mateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction b)
      (CategoryTheory.mateEquiv
        (Scheme.Modules.pullbackPushforwardAdjunction π)
        (Scheme.Modules.pullbackPushforwardAdjunction f)
        (moduleSquarePullback j π f b h)) = _
  exact (CategoryTheory.iterated_mateEquiv_conjugateEquiv
    (Scheme.Modules.pullbackPushforwardAdjunction π)
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction b)
    (Scheme.Modules.pullbackPushforwardAdjunction j)
    (moduleSquarePullback j π f b h)).trans
      (moduleSquarePullbackIso_conjugate j π f b h)

end ArithCoh.RelativeCanonical
