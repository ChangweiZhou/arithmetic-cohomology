module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Literal adjunction-unit formulas for the canonical composition and open
restriction comparisons. These normalize the original affine conormal square
and the independently constructed geometric point fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {X Y Z : Scheme.{u}}

theorem originalPullbackComp_unit (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
      (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  simpa only [Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    Adjunction.comp_unit_app, Functor.comp_obj, Category.assoc] using h.symm

theorem originalRestrictPullback_unit (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules) :
    (Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction j) (Scheme.Modules.pullbackPushforwardAdjunction j) M

theorem originalRestrictPullback_unit_inv (j : X ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M) =
      (Scheme.Modules.restrictAdjunction j).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction j) (Scheme.Modules.restrictAdjunction j) M

theorem originalRestrictPullback_unit_section (j : X ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).app (j ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).app U s) =
      M.presheaf.map (homOfLE (j.image_preimage_le U)).op s := by
  exact congrArg
    (fun q : M ⟶ (Scheme.Modules.pushforward j).obj (M.restrict j) => q.app U s)
    (originalRestrictPullback_unit_inv j M)

end ArithCoh.Archimedean
