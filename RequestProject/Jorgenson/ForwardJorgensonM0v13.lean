module

public import RequestProject.Jorgenson.ForwardJorgensonM0v12
public import RequestProject.Jorgenson.JoLu.ScalarNeckDefectTower

/-!
# Milestone M0v13: the scalar neck residual discharged

`JoLu.ScalarNeckDefect.towerNeckResidual` proves `TowerNeckResidual S` for every supply
(`JoLu.ScalarNeckDefect.scalarConstNeckResidual_matched` at the chosen matched cut data), so the
hypothesis `hN` of `jorgenson_theorem_3_13_M0v12` is removed.

* **`jorgenson_theorem_3_13_M0v13`**: Theorem 3.13 on `M0ClassV2` from `hD : CitedDeligne`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v13

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.TowerRefined

/-- **Milestone M0v13**: Theorem 3.13 on `M0ClassV2` from `hD : CitedDeligne` alone. -/
theorem jorgenson_theorem_3_13_M0v13 (hD : CitedDeligne) (X : GeometricSurface)
    (hX : M0ClassV2 X) : X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  ForwardJorgensonM0v12.jorgenson_theorem_3_13_M0v12 hD
    (JoLu.ScalarNeckDefect.towerNeckResidual towerSupplyR) X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v13
