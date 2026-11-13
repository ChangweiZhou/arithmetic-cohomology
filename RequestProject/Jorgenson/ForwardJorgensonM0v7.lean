module

public import RequestProject.Jorgenson.ForwardJorgensonM0v6
public import RequestProject.Jorgenson.Degeneration.TowerChordOpenFinal
public import RequestProject.Jorgenson.Gluing.GluingAssemblyGate
public import RequestProject.Jorgenson.JoLu.ScalarGate

/-!
# Milestone M0v7: Theorem 3.13 with unconditional tower Fay data

`LiftBilinearMarkedR` is proved (`liftBilinearMarkedR_proved`), so the route-D tower supply
`towerSupply7 := towerSupply3 liftBilinearMarkedR_proved` carries Fay data with no hypotheses.
The remaining inputs are the cited Deligne input `hD`, the Jo/Lu input `Jo` (C3, equivalently
the scalar matched gate), the theta input `T` (C5) and the spin gluing gate, the latter reduced
to the per-surface residuals `GateResiduals`.
-/

@[expose] public section

open Set Filter Topology

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v7

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-- The route-D tower supply, built with the proved coupling identity. -/
noncomputable abbrev towerSupply7 : SupplyOfPairs := towerSupply3 liftBilinearMarkedR_proved

/-- Its Fay data, with no hypotheses. -/
noncomputable abbrev towerFay7 : FayBaseDataEv towerSupply7 :=
  towerFayBaseDataEv3 liftBilinearMarkedR_proved

/-- **Milestone M0v7.** Theorem 3.13 for every `X` in `M0ClassV2`, from `hD`, `Jo`, `T` and the
matched spin gate on the unconditional tower supply. -/
theorem jorgenson_theorem_3_13_M0v7 (hD : CitedDeligne) (Jo : CitedJoLuOnPairs towerSupply7)
    (T : CitedThetaEvV3 towerSupply7 towerFay7) (hG : GluingGateMatched towerSupply7)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  ForwardJorgensonM0v6.jorgenson_theorem_3_13_M0v6 liftBilinearMarkedR_proved hD Jo T hG X hX

/-- **M0v7 with the gluing gate replaced by its residuals** (`GateResiduals`, four uniform
estimates per surface at a cut radius `r₀`) and Jo by the scalar matched gate. -/
theorem jorgenson_theorem_3_13_M0v7_residuals (hD : CitedDeligne)
    (Gs : JoLu.GluingGateScalarMatched towerSupply7)
    (T : CitedThetaEvV3 towerSupply7 towerFay7) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 4)
    (R : Gluing.GluingAssembly.GateResiduals towerSupply7 r₀)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v7 hD (JoLu.citedJoLuOnPairs_of_scalarGate towerSupply7 Gs) T
    (Gluing.GluingAssembly.gluingGateMatched_of_residualsEv towerSupply7 towerFay7
      T.toCitedThetaEv hr₀ hr₀' R) X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v7
