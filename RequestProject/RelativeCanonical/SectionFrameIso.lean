module

public import RequestProject.ClosedImmersion.OpenRestriction
public import RequestProject.Reuse.AnthropicModuleFrames

@[expose] public section

/-!
# An actual generating section supplies the local scalar sheaf isomorphism

Uncompiled point-fibre prerequisite. This uses the original `IsFrameOn`
producer for the Cartier ideal, avoiding unrelated projective-coordinate
and determinant modules. The map is literally scalar multiplication by
the original section on every subopen.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
  (s : Γ(F, U)) (hs : Scheme.Modules.IsFrameOn s U)

/-- The original section generates the original restricted module on every subopen. -/
def sectionFrameCoordinates (W : X.Opens) (hW : W ≤ U) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(F, W) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (Γ(X, W)) (Γ(F, W))
      (F.presheaf.map (homOfLE hW).op s)) (hs hW hW)

/-- The actual unit-to-module isomorphism over the chosen open. -/
def sectionFrameOverUnitIso :
    SheafOfModules.unit (X.ringCatSheaf.over U) ≅ F.over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W => (sectionFrameCoordinates F U s hs W.unop.left W.unop.hom.le).toModuleIso)
      (by
        intro W V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        symm
        refine (F.val.map_smul f.unop.left.op
          (show Γ(X, W.unop.left) from g)
          (F.presheaf.map (homOfLE W.unop.hom.le).op s)).trans ?_
        congr 1
        change F.presheaf.map f.unop.left.op
          (F.presheaf.map (homOfLE W.unop.hom.le).op s) =
            F.presheaf.map (homOfLE V.unop.hom.le).op s
        exact (ConcreteCategory.congr_hom
          (F.presheaf.map_comp (homOfLE W.unop.hom.le).op f.unop.left.op) s).symm))

/-- The scalar frame of the actual restriction along the actual open immersion. -/
def sectionFrameRestrictionUnitIso :
    F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv U).app F).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso (sectionFrameOverUnitIso F U s hs).symm ≪≫
    U.sheafOfModulesEquivOverUnit X.ringCatSheaf

/-- No change to the original section is hidden by the categorical packaging. -/
theorem sectionFrameOverUnitIso_apply (W : X.Opens) (hW : W ≤ U) (r : Γ(X, W)) :
    (sectionFrameOverUnitIso F U s hs).hom.val.app
        (op (Over.mk (homOfLE hW))) r =
      r • F.presheaf.map (homOfLE hW).op s := rfl

end ArithCoh.RelativeCanonical
