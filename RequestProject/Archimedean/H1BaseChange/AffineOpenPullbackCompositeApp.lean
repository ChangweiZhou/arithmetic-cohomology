import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComposite

/-! Pointwise composition API, with the six section carriers fixed explicitly. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
  (h : hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec)

set_option stderrAsMessages false

theorem composite_hom_app_apply (W : (Spec Γ(X, f ⁻¹ᵁ U)).Opens)
    (t : Γ(source f N U hU hV, W)) :
    (composite f N U hU hV h).hom.app W t =
      (pullbackToRestrict f N U hU hV).hom.app W
        ((decomposePullback f N U hU hV).hom.app W
          ((squarePullback f N U hU hV h).hom.app W
            ((composePullback f N U hU hV).hom.app W
              ((restrictToPullback f N U hU hV).hom.app W t)))) := by
  run_tac do
    let stderr ← IO.getStderr
    stderr.putStr "COMPOSITE APP phase 0: theorem entry\n"
    stderr.flush
  exact congrArg
    (fun k : Γ(source f N U hU hV, W) ⟶ Γ(target f N U hU hV, W) => k t)
    (composite_hom_app f N U hU hV h W)

#eval show IO Unit from do
  let stderr ← IO.getStderr
  stderr.putStr "COMPOSITE APP phase 1: declaration accepted\n"
  stderr.flush

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
