import Iut.SourceFaithful.Algebra.PullbackTwistFrameKernel
/-! SOURCE ONLY, not registered or checked. Prospective counit lemma. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
namespace Iut.SourceFaithful.PullbackTwistFrameKernel
universe u
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X) {ι : Type}
  {U : ι → Opens X} (c : ModCocycle U) (hU : ⨆ i, U i = ⊤)

def negativePushforwardComparison :=
  Functor.isoWhiskerRight (modTwistFunctorCongr (cocycleComap_inv f c).symm)
    (SheafOfModules.pushforward f.toRingSheafHom) ≪≫
      modTwistFunctorPushforwardIso f c⁻¹

set_option backward.isDefEq.respectTransparency false in
theorem pushforward_counit_square (N : SheafOfModules.{u} Y.ringSheaf) :
    (modTwistEquivalence c hU).counit.app
        ((SheafOfModules.pushforward f.toRingSheafHom).obj N) =
      (modTwistFunctor c).map ((negativePushforwardComparison f c).inv.app N) ≫
        (pushforwardModTwistIso f c
          ((modTwistFunctor (cocycleComap f c)⁻¹).obj N)).inv ≫
        (SheafOfModules.pushforward f.toRingSheafHom).map
          ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).counit.app N) := by
  apply (cancel_mono (modTwistOneIso
    ((SheafOfModules.pushforward f.toRingSheafHom).obj N) hU).inv).mp
  apply modHom_ext
  intro V s
  apply modTwist_ext
  intro i
  -- Only explicit counit/contraction maps occur; no adjusted-unit coefficient.
  simp [negativePushforwardComparison, Equivalence.counit, modTwistEquivalence,
    Equivalence.mk, modTwistFunctorPushforwardIso, pushforwardModTwistIso,
    pushforwardModTwistHom, pushforwardModTwistInv,
    modTwistFunctorCompIso, modTwistFunctorCongr, modTwistFunctorOneIso,
    modTwistOneIso, modTwistComp_modTwistMap_app,
    modTwistComp_modTwistTwistHom_app, modTwistComp_toModTwistOne_app]
end Iut.SourceFaithful.PullbackTwistFrameKernel
