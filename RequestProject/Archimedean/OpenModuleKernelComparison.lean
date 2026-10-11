import RequestProject.Archimedean.AffineQuasicoherentRestriction
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The actual restriction functor preserves categorical kernels. This is the
explicit right-adjoint proof from TwistGeneration/RestrictionKernels at pinned
arithmetic-cohomology commit 123b6877, isolated from finite-presentation work. -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

local instance originalKernelHasSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance originalKernelWeakSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasWeakSheafify J AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance originalKernelLocallyBijective {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance
local instance originalKernelSheafCompose {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) := inferInstance

namespace ArithCoh.Archimedean

theorem originalRestriction_preservesFiniteLimits {X Y : Scheme.{u}}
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

def originalRestrictKernelIso {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    {M N : X.Modules} (f : M ⟶ N) :
    (kernel f).restrict g ≅ kernel ((Scheme.Modules.restrictFunctor g).map f) := by
  haveI := originalRestriction_preservesFiniteLimits g
  exact PreservesKernel.iso (Scheme.Modules.restrictFunctor g) f

end ArithCoh.Archimedean
