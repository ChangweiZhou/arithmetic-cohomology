module

public import RequestProject.TwistGeneration.CoherentRestriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Actual open restriction commutes with categorical kernels. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
local instance {C : Type u} [Category.{u} C] (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) := inferInstance

namespace ArithCoh.TwistGeneration

/-- Restriction is a limit-preserving actual sheaf-of-modules pushforward on the open site. -/
theorem restrict_preservesFiniteLimits {X Y : Scheme.{u}}
    (g : Y ⟶ X) [IsOpenImmersion g] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor g) := by
  let α : Y.presheaf ⟶ g.opensFunctor.op ⋙ X.presheaf :=
    { app U := (g.appIso U.unop).inv }
  let φ : Y.ringCatSheaf ⟶
      (g.opensFunctor.sheafPushforwardContinuous RingCat.{u}
        (_root_.Opens.grothendieckTopology Y) (_root_.Opens.grothendieckTopology X)).obj
          X.ringCatSheaf := ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  haveI : (PresheafOfModules.pushforward.{u} φ.val).IsRightAdjoint := inferInstance
  haveI : (SheafOfModules.pushforward.{u} φ).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u} φ).isRightAdjoint
  exact inferInstanceAs (PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ))

/-- Canonical restriction of the actual categorical kernel. -/
def restrictKernelIso {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    {M N : X.Modules} (f : M ⟶ N) :
    (kernel f).restrict g ≅ kernel ((Scheme.Modules.restrictFunctor g).map f) := by
  haveI := restrict_preservesFiniteLimits g
  exact PreservesKernel.iso (Scheme.Modules.restrictFunctor g) f

end ArithCoh.TwistGeneration
