import Oka.Geometry.RingedSpace.LocallyRingedSpace.CocycleTwist
/-! Coefficient behavior of an explicit cocycle-equality transport, proved
before specialization to original arithmetic fields. No coherence conclusion
is assumed: the equality hab here only identifies two target cocycles. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.CocycleCongrPostcomposeFrame
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X) {ι : Type}
  {V : ι → Opens Y} {a b : ModCocycle V} (hab : a=b)
  (M : SheafOfModules.{u} X.ringSheaf)
  (e : M ⟶ (SheafOfModules.pushforward f.toRingSheafHom).obj
    (modTwist (SheafOfModules.unit Y.ringSheaf) b))

private theorem inverse_coeff {W : Opens Y}
    (t : (modTwist (SheafOfModules.unit Y.ringSheaf) b).val.obj (op W)) (i : ι) :
    modTwistComp (((modTwistFunctorCongr hab).app (SheafOfModules.unit Y.ringSheaf)).inv.val.app
      (op W) t) i = modTwistComp t i := rfl

/-- Explicit inverse cocycle-equality transport changes no frame coefficient. -/
theorem postcompose_inv_frame (W : Opens X) (s : M.val.obj (op W)) (i : ι) :
    modTwistComp (((e ≫ (SheafOfModules.pushforward f.toRingSheafHom).map
      ((modTwistFunctorCongr hab).app (SheafOfModules.unit Y.ringSheaf)).inv).val.app
        (op W)) s) i = modTwistComp (e.val.app (op W) s) i := by
  let t := e.val.app (op W) s
  have hp := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom
    ((modTwistFunctorCongr hab).app (SheafOfModules.unit Y.ringSheaf)).inv.val (op W) t
  exact (congrArg (fun z ↦ modTwistComp z i) hp).trans (inverse_coeff hab t i)
end Iut.SourceFaithful.CocycleCongrPostcomposeFrame
#print axioms Iut.SourceFaithful.CocycleCongrPostcomposeFrame.postcompose_inv_frame
