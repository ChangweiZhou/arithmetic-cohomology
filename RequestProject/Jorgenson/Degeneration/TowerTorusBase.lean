module

public import RequestProject.Jorgenson.Degeneration.TowerTorusBaseSeeds
public import RequestProject.Jorgenson.Degeneration.TowerFayBase

/-!
# The base residual of the Fay tower is proved

* **`torusBaseResidual : ∀ d, TorusBaseResidual d`** (`towerTorusBaseResidual`: the torus marking
  pushed to the extended atlas, spin characteristic `0`, period matrix `Ωt (towerB d)`, and the
  constructed seeds of every marked pair of the extended torus atlas);
* `torusLevelFayData d : TowerFay (torusLevel d)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusBase

open ArithCoh.Jorgenson.Degeneration.PairTower

/-- **The base residual of the Fay tower.** -/
theorem torusBaseResidual : ∀ d, TorusBaseResidual d := fun d => towerTorusBaseResidual d

/-- **The Fay data of the bottom level**, unconditionally. -/
def torusLevelFayData (d : ℕ) : TowerFay (torusLevel d) := torusLevelFay (torusBaseResidual d)

end ArithCoh.Jorgenson.Degeneration.TowerTorusBase
