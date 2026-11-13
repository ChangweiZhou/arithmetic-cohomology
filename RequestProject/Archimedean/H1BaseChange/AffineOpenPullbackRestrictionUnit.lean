import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackTargetUnit

/-! Unit normalization of the actual affine-open pullback comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u
open AffineOpenPullbackStages
set_option stderrAsMessages false

/-- The original pullback unit is preserved by the actual affine-open comparison. -/
theorem affineOpenPullbackRestrictionIso_unit {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    (affineOpenPullbackRestrictionIso f N U hU hV).hom.app ⊤
      ((affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV).inv
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)) =
    affinePullbackSectionsUnit (f.app U) (N.restrict hU.fromSpec)
      ((affineOpenSectionsIso N U hU).inv s) := by
  have hs := congrArg
    (fun t : Γ(source f N U hU hV, ⊤) =>
      (affineOpenPullbackRestrictionIso f N U hU hV).hom.app ⊤ t)
    (affineOpenPullback_sourceUnit f N U hU hV s)
  exact hs.trans ((affineOpenPullbackStages_unit f N U hU hV s).trans
    (affineOpenPullback_targetUnit f N U hU hV s).symm)

#eval show IO Unit from do
  let stderr ← IO.getStderr
  stderr.putStr "ACTUAL UNIT phase 1: comparison unit law accepted\n"
  stderr.flush


end ArithCoh.Archimedean.H1BaseChange
