module

public import RequestProject.Jorgenson.Degeneration.TowerFayFinalStep
public import RequestProject.Jorgenson.Degeneration.TowerFay2Assembly

/-!
# Route D, final: the synchronized route-D tower and `FayBaseDataEv` of its supply

From the radial coupling residual `hL : LiftBilinearMarkedR` alone (all other inputs proved:
`levelAnalytic3_proved`, `neckClosing`, `closurePeriods`, `stepRestrict`, `stepArcProps`,
`stepExact`, `stepRadial`, the torus base `torusFay3`):

* `FayLevel3.nextR`, **`syncLevel3R hL j r : FayLevel3 (1 + j) r`** (`syncLevel3R 0 r` is the flat
  torus level `torusFayLevel3 r`);
* `pairNSync3 hL`, **`towerSupply3 hL : SupplyOfPairs`** (pair 0: `pairZeroSync pairZeroN₀`, pair
  `n + 1`: the synchronized pair of level `n`);
* **`towerFayBaseDataEv3 hL : FayBaseDataEv (towerSupply3 hL)`**: both members' eventual fibre
  markings are `eventualFibreMarkings3 neckClosing closurePeriods levelAnalytic3_proved`, pair 0's
  are `pairZeroSyncFayCore_I₁Prop_holds`, `pairZeroSyncFayCore_I₀Prop`;
* **`nonempty_towerFayBaseDataEv_of_R`**, **`nonempty_towerFayBaseDataEv_of_liftBilinearMarked`**:
  `∃ S, Nonempty (FayBaseDataEv S)` from `LiftBilinearMarkedR`, resp. `LiftBilinearMarked`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFayFinal

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.PairZero ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay3
open ArithCoh.Jorgenson.Degeneration.TowerDual

variable (hL : LiftBilinearMarkedR)

/-- The synchronized plumbing parameter of a route-D level. -/
def FayLevel3.paramR {g d : ℕ} (F : FayLevel3 g (d + 1)) : Parameter :=
  param3 F.L F.T

/-- **The next route-D level**: plumbing at the synchronized parameter. -/
def FayLevel3.nextR {g d : ℕ} (F : FayLevel3 g (d + 1)) : FayLevel3 (g + 1) d :=
  ⟨F.L.step (FayLevel3.paramR F), next3R hL F.L F.T⟩

/-- **The synchronized route-D tower over the flat torus**: level `j` with `r` reserved pairs
left. -/
def syncLevel3R : (j r : ℕ) → FayLevel3 (1 + j) r
  | 0, r => torusFayLevel3 r
  | j + 1, r => FayLevel3.nextR hL (syncLevel3R j (r + 1))

theorem syncLevel3R_zero (r : ℕ) : syncLevel3R hL 0 r = torusFayLevel3 r := rfl

theorem syncLevel3R_succ (j r : ℕ) :
    syncLevel3R hL (j + 1) r = FayLevel3.nextR hL (syncLevel3R hL j (r + 1)) := rfl

/-- **Eventual fibre markings of every route-D level** (unconditional: `levelAnalytic3_proved`). -/
theorem eventualFibreMarkings3_proved {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L) :
    EventualFibreMarkings L T.toTowerFay :=
  eventualFibreMarkings3 neckClosing closurePeriods TowerDualForms.levelAnalytic3_proved L T

/-- The synchronized pair of a route-D level. -/
def fayLevelPair3 {g d : ℕ} (F : FayLevel3 g (d + 1)) (n : ℕ) (hn : g = n) :
    GeometricPairData n :=
  levelPair F.L (FayLevel3.paramR F) F.T.toTowerFay (FayLevel3.nextR hL F).T.toTowerFay n hn

/-- **Its eventual Fay data**: both fibre markings from `eventualFibreMarkings3_proved`. -/
def fayLevelPairFay3 {g d : ℕ} (F : FayLevel3 g (d + 1)) (n : ℕ) (hn : g = n) :
    FayPairDataEv (fayLevelPair3 hL F n hn) :=
  levelPairFay F.L (FayLevel3.paramR F) F.T.toTowerFay (FayLevel3.nextR hL F).T.toTowerFay n hn
    (eventualFibreMarkings3_proved F.L F.T)
    (eventualFibreMarkings3_proved (FayLevel3.nextR hL F).L (FayLevel3.nextR hL F).T)

/-- **The synchronized supply of pairs of the route-D tower.** -/
def pairNSync3 : ∀ n, GeometricPairData n
  | 0 => pairZeroSync pairZeroN₀
  | n + 1 => fayLevelPair3 hL (syncLevel3R hL n 1) (n + 1) (by omega)

/-- The synchronized route-D supply. -/
def towerSupply3 : SupplyOfPairs where
  geom := pairNSync3 hL

/-- **`FayBaseDataEv` of the synchronized route-D supply**, from `LiftBilinearMarkedR` alone. -/
def towerFayBaseDataEv3 : FayBaseDataEv (towerSupply3 hL) where
  fay
    | 0 => pairZeroSyncFay pairZeroSyncFayCore_I₁Prop_holds pairZeroSyncFayCore_I₀Prop
    | n + 1 => fayLevelPairFay3 hL (syncLevel3R hL n 1) (n + 1) (by omega)

/-- **`FayBaseDataEv` for a synchronized supply from the radial coupling residual alone.** -/
theorem nonempty_towerFayBaseDataEv_of_R (hL : LiftBilinearMarkedR) :
    ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S) :=
  ⟨towerSupply3 hL, ⟨towerFayBaseDataEv3 hL⟩⟩

/-- **`FayBaseDataEv` for a synchronized supply from `LiftBilinearMarked` alone.** -/
theorem nonempty_towerFayBaseDataEv_of_liftBilinearMarked (hB : LiftBilinearMarked) :
    ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S) :=
  nonempty_towerFayBaseDataEv_of_R (liftBilinearMarkedR_of hB)

end ArithCoh.Jorgenson.Degeneration.TowerFayFinal
