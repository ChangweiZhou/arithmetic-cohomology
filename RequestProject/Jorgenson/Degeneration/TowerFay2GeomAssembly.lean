module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomSpin
public import RequestProject.Jorgenson.Degeneration.TowerFay2Assembly

/-!
# The redesigned tower with its geometric residuals proved

`nonempty_towerFayBaseDataEv2` reduced `FayBaseDataEv` to `TorusArcResidual` and
`StepResiduals`; the geometric part of `StepResiduals` is proved
(`stepResiduals_of_analytic`), so the remaining residuals are the torus arcs and the two analytic
ones, `LevelAnalytic2` and `LiftBilinearMarked`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2

/-- **`FayBaseDataEv` from the torus arc residual and the analytic residuals.** -/
theorem nonempty_towerFayBaseDataEv2_of_analytic (hB : ∀ d, TorusArcResidual d)
    (hA : LevelAnalytic2) (hL : LiftBilinearMarked) :
    ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S) :=
  nonempty_towerFayBaseDataEv2 hB (stepResiduals_of_analytic hA hL)

end ArithCoh.Jorgenson.Degeneration.TowerFay2
