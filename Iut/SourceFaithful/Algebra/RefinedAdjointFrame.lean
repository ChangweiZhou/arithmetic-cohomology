import Iut.SourceFaithful.Algebra.PullbackTwistCounitKernel
/-! Coefficient formula for a refined twist comparison composed with its
explicit unit mate, proved before any concrete field/tower specialization. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.RefinedAdjointFrame
open PullbackTwistCounitKernel
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X) {ι : Type}
  {U : ι → Opens X} {V : ι → Opens Y} (hV : ∀ i, V i ≤ sourcePreimage f (U i))
  (c : ModCocycle U) (d : ModCocycle V)
  (e : modTwist (SheafOfModules.unit Y.ringSheaf) (cocycleComap f c) ⟶
    modTwist (SheafOfModules.unit Y.ringSheaf) d)
  (he : ∀ W (t : (modTwist (SheafOfModules.unit Y.ringSheaf) (cocycleComap f c)).val.obj
      (op W)) i,
    modTwistComp (e.val.app (op W) t) i =
      modTwistSectionsEquiv (cocycleComap f c) i (inf_le_right.trans (hV i))
        (modRes t (W ⊓ V i) inf_le_left))

include he in
theorem composite_frame (W : Opens X)
    (s : (modTwist (SheafOfModules.unit X.ringSheaf) c).val.obj (op W)) (i : ι) :
    modTwistComp (((unitTwistToPushforward f c ≫
      (SheafOfModules.pushforward f.toRingSheafHom).map e).val.app (op W)) s) i =
      modRes (sourceSection f (modTwistComp s i)) (sourcePreimage f W ⊓ V i)
        (inf_le_inf le_rfl (hV i)) := by
  let t := (unitTwistToPushforward f c).val.app (op W) s
  have hp := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom e.val (op W) t
  have hc := congrArg (fun z ↦ modTwistComp z i) hp
  refine hc.trans ?_
  refine (he (sourcePreimage f W) t i).trans ?_
  simp only [modTwistSectionsEquiv_apply, modTwistComp_res, modRes_res]
  exact congrArg (fun z ↦ modRes z (sourcePreimage f W ⊓ V i)
    (inf_le_inf le_rfl (hV i))) (unitTwistToPushforward_frame f c W s i)
end Iut.SourceFaithful.RefinedAdjointFrame
#print axioms Iut.SourceFaithful.RefinedAdjointFrame.composite_frame
