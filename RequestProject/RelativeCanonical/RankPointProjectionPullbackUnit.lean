module

public import FaltingsOriginalPullbackUnitNaturality
public import RequestProject.RelativeCanonical.PullbackUnit

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Pullback-unit normalization for an actual coordinate morphism

UNCOMPILED SOURCE-ONLY AUXILIARY; no acceptance or final transition claim.

The accepted scalar-frame argument uses only the forward map of the frame.
It therefore applies to each actual finite-free coordinate projection,
which is a morphism to the structure-module unit and need not be invertible.
This source proves that categorical unit identity and its section formula.
It does not assume a point-coordinate comparison, change the fibre carrier,
or assert the still-unproved rank-n tilde/Gamma normalization.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y T : Scheme.{0}} (f : T ⟶ Y) (j : Y ⟶ X)
  [IsOpenImmersion j] (F : X.Modules)
  (g : F.restrict j ⟶ SheafOfModules.unit Y.ringCatSheaf)

/-- The genuine pullback-unit square for any original coordinate morphism.
In the rank-n application, g is the frame followed by its actual a-th
free-sheaf projection. No invertibility of that projection is required. -/
theorem localCoordinateMorphismPullback_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F ≫
      (Scheme.Modules.pushforward (f ≫ j)).map
        ((Scheme.Modules.pullbackComp f j).inv.app F ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ g) ≫
          (pullbackUnitIso f).hom) =
    (Scheme.Modules.restrictAdjunction j).unit.app F ≫
      (Scheme.Modules.pushforward j).map
        (g ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app
        (SheafOfModules.unit T.ringCatSheaf) := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ g
  let b := (Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom
  have hf :
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback j).obj F) ≫
        (Scheme.Modules.pushforward f).map b =
      a ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom) = _
    rw [Adjunction.homEquiv_naturality_left]
    congr 1
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  change _ ≫ (Scheme.Modules.pushforward (f ≫ j)).map
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫ b) = _
  rw [Functor.map_comp, ← Category.assoc,
    ArithCoh.Archimedean.originalPullbackComp_unit]
  rw [Category.assoc, Category.assoc,
    ← (Scheme.Modules.pushforwardComp f j).hom.naturality b]
  change _ ≫ (_ ≫ (Scheme.Modules.pushforward j).map
    ((Scheme.Modules.pushforward f).map b) ≫ _) = _
  rw [← Category.assoc
    ((Scheme.Modules.pushforward j).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback j).obj F)))
    ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pushforward f).map b))
    ((Scheme.Modules.pushforwardComp f j).hom.app _),
    ← Functor.map_comp, hf]
  dsimp only [a]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F)
    ((Scheme.Modules.pushforward j).map
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F)),
    ArithCoh.Archimedean.originalRestrictPullback_unit_inv]

/-- Evaluating the same categorical square gives the original scalar
coefficient on every source open, prior to the final point-top restriction. -/
theorem localCoordinateMorphismPullback_unit_section
    (V : X.Opens) (s : Γ(F, V)) :
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ g) ≫
      (pullbackUnitIso f).hom).app ((f ≫ j) ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F).app V s) =
    f.app (j ⁻¹ᵁ V)
      (g.app (j ⁻¹ᵁ V)
        (F.presheaf.map (homOfLE (j.image_preimage_le V)).op s)) := by
  exact congrArg
    (fun q : F ⟶ (Scheme.Modules.pushforward (f ≫ j)).obj
      (SheafOfModules.unit T.ringCatSheaf) => q.app V s)
    (localCoordinateMorphismPullback_unit f j F g)

end ArithCoh.RelativeCanonical
