module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Actual pullback units under composition and open restriction

These are unit identities for the existing canonical isomorphisms. They
supply the coherence needed before transporting affine section comparisons
to arbitrary affine opens; existence of an isomorphism alone is not used as
a compatibility assumption.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.SerreLambda

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Modules)

/-- The pullback-composition isomorphism is the actual mate of the canonical
pushforward-composition isomorphism, so their units satisfy this square. -/
theorem pullbackUnit_comp_inv :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app F ≫
      (Scheme.Modules.pushforwardComp f g).hom.app
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F)) =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F ≫
      (Scheme.Modules.pushforward (f ≫ g)).map ((Scheme.Modules.pullbackComp f g).inv.app F) := by
  simpa only [Scheme.Modules.conjugateEquiv_pullbackComp_inv] using
    unit_conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
      (Scheme.Modules.pullbackComp f g).inv F

/-- In the forward direction, the composite unit becomes exactly the unit
of the composite morphism after the actual pullback comparison. -/
theorem pullbackUnit_comp_hom :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app F ≫
      (Scheme.Modules.pushforwardComp f g).hom.app
        ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj F))) ≫
      (Scheme.Modules.pushforward (f ≫ g)).map ((Scheme.Modules.pullbackComp f g).hom.app F) =
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F := by
  rw [pullbackUnit_comp_inv, Category.assoc, ← Functor.map_comp]
  simp

variable [IsOpenImmersion f] (G : Y.Modules)

/-- The actual restriction/pullback comparison takes the restriction unit to
the pullback unit. Restriction's unit is already the genuine restriction map. -/
theorem pullbackUnit_restrict :
    (Scheme.Modules.restrictAdjunction f).unit.app G ≫
      (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app G) =
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G :=
  Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) G

end ArithCoh.SerreLambda
