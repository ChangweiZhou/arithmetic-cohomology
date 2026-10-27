import Iut.SourceFaithful.Algebra.PullbackTwistCounitKernel
import Iut.SourceFaithful.Algebra.AdjunctionTwistMates
/-! Source assembly of the full canonical frame statement from separately
checked counit and triangle kernels. No square or marking is a hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.PullbackTwistFrameKernel
open PullbackTwistCounitKernel
export PullbackTwistCounitKernel (sourcePreimage sourceSection sourceSection_res
  cocycleComap cocycleComap_inv preim_cover pushforwardModTwistHom
  pushforwardModTwistInv pushforwardModTwistIso modTwistFunctorPushforwardIso
  pullbackModulesTwistIso unitTwistToPushforward unitTwistToPushforward_frame
  canonicalPullbackLineHom canonicalPullbackLineHom_adjoint pullbackUnitComparison
  negativePushforwardComparison pushforward_counit_square)
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X) {ι : Type}
  {U : ι → Opens X} (c : ModCocycle U) (hU : ⨆ i, U i = ⊤)

/-- Full canonical frame coherence, obtained by applying PURE mates coherence
to the exact existing comparisons and the independently checked actual square. -/
theorem pullbackUnitComparison_hom_eq (hU : ⨆ i, U i = ⊤) :
    (pullbackUnitComparison f c hU).hom = canonicalPullbackLineHom f c := by
  apply (f.pullbackModulesAdj.homEquiv _ _).injective
  have h := AdjunctionTwistMates.homEquiv_comparison
    (SheafOfModules.pushforward f.toRingSheafHom)
    (modTwistEquivalence c hU)
    (modTwistEquivalence (cocycleComap f c) (preim_cover f hU))
    (modTwistFunctorPushforwardIso f c) (negativePushforwardComparison f c)
    (fun N ↦ pushforward_counit_square f c hU N)
    f.pullbackModulesAdj (SheafOfModules.unit X.ringSheaf)
      (SheafOfModules.unit Y.ringSheaf) f.pullbackModulesUnitIso.hom
  have hu : f.pullbackModulesAdj.homEquiv (SheafOfModules.unit X.ringSheaf)
      (SheafOfModules.unit Y.ringSheaf) f.pullbackModulesUnitIso.hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingSheafHom
  have hm := congrArg (fun z ↦ (modTwistFunctor c).map z ≫
    (pushforwardModTwistIso f c (SheafOfModules.unit Y.ringSheaf)).inv) hu
  exact h.trans (hm.trans (canonicalPullbackLineHom_adjoint f c).symm)
end Iut.SourceFaithful.PullbackTwistFrameKernel
#print axioms Iut.SourceFaithful.PullbackTwistFrameKernel.pullbackUnitComparison_hom_eq
