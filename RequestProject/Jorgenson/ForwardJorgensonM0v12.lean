module

public import RequestProject.Jorgenson.ForwardJorgensonM0v11
public import RequestProject.Jorgenson.JoLu.ScalarGateFinal

/-!
# Milestone M0v12: the scalar gate reduced to the neck residual

`JoLu.ScalarGateFinal` assembles every committed scalar piece (R1/R2 volume splits, R3b
Hilbert–Schmidt, R3c Dirichlet cancellation at matched radii, `hΦ` from the heat-coefficient
cancellations, the 4-mode Krein split, the `C⊥` bounds from `ScalarCmpData.ofTraceIsoCapConj`,
the constant block at large `λ` and its `m → ∞` limit) into the scalar matched gate
`JoLu.GluingGateScalarMatched S`, with the per-pair neck residual
`JoLu.ScalarGateFinal.TowerNeckResidual S` (`ScalarLim.ScalarConstNeckResidual` of the chosen
matched cut data `towerCut` of every pair) as the only hypothesis.

* **`jorgenson_theorem_3_13_M0v12`**: Theorem 3.13 on `M0ClassV2` from `hD : CitedDeligne` and
  the neck residual of the refined tower `towerSupplyR`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v12

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.TowerRefined

/-- **Milestone M0v12**: Theorem 3.13 on `M0ClassV2` from `hD` and the scalar neck residual
`ScalarConstNeckResidual` of the chosen matched cut data of every pair of the refined tower
`towerSupplyR`. -/
theorem jorgenson_theorem_3_13_M0v12 (hD : CitedDeligne)
    (hN : JoLu.ScalarGateFinal.TowerNeckResidual towerSupplyR)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  ForwardJorgensonM0v11.jorgenson_theorem_3_13_M0v11 hD
    (JoLu.ScalarGateFinal.gluingGateScalarMatched_of_neckResidual towerSupplyR hN) X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v12
