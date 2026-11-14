module

public import RequestProject.Jorgenson.JoLu.ScalarNeckDefect
public import RequestProject.Jorgenson.JoLu.ScalarGateFinal

/-!
# R3e: the neck residual of every supply

`ScalarNeckDefect.scalarConstNeckResidual_matched` applied to the chosen matched cut data
`ScalarGateFinal.towerCut` (`r₀ = 1/8`, `Lcap m = m + 20 → ∞`, matched radii):

* **`towerNeckResidual`**: `TowerNeckResidual S` for every `SupplyOfPairs S`.
-/

@[expose] public noncomputable section

open Filter Topology
open ArithCoh.Jorgenson.ForwardJorgensonM0
open ArithCoh.Jorgenson.JoLu.ScalarGateFinal

namespace ArithCoh.Jorgenson.JoLu.ScalarNeckDefect

/-- **The neck residual of every supply of pairs.** -/
theorem towerNeckResidual (S : SupplyOfPairs) : TowerNeckResidual S := fun _ =>
  scalarConstNeckResidual_matched _ (towerCut_matched _) tendsto_finalLcap

end ArithCoh.Jorgenson.JoLu.ScalarNeckDefect
