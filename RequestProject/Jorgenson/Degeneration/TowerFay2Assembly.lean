module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Step
public import RequestProject.Jorgenson.Degeneration.TowerFay2Torus
public import RequestProject.Jorgenson.Degeneration.TowerFayAssembly
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaClose
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Analytic

/-!
# The synchronized tower of the redesigned data and `FayBaseDataEv` of its supply

As `TowerFayAssembly`, with `TowerFay2` instead of `TowerFay`:

* `FayLevel2 g d`, `FayLevel2.next` (plumbing at the synchronized parameter `stepIndex2`);
* `syncLevel2 hB hR j r : FayLevel2 (1 + j) r`: `syncLevel2 0 r = torusLevel r` with
  `torusFay2 r (hB r)`, `syncLevel2 (j+1) r = (syncLevel2 j (r+1)).next`;
* `pairNSync2`, `towerSupplySync2 : SupplyOfPairs`;
* **`towerFayBaseDataEv2 hB hR : FayBaseDataEv (towerSupplySync2 hB hR)`** — the eventual fibre
  markings of both members of every pair are `eventualFibreMarkings2` (no `MarkingLift` residual),
  pair 0's two fibre markings are the proved `pairZeroSyncFayCore_I₁Prop_holds`,
  `pairZeroSyncFayCore_I₀Prop`;
* `nonempty_towerFayBaseDataEv2`.

The residuals are exactly: `TorusArcResidual d` (all `d`; arcs on the torus base) and
`StepResiduals` = `NeckClosing`, `ClosurePeriods`, `LevelAnalytic2` (`LevelPeriodSymm`,
`LevelAreaBasis`, `LevelAbelJacobiMod`), `StepRestrict`, `LiftBilinearMarked`, `StepArcProps`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.PairZero ArithCoh.Jorgenson.Degeneration.PairTower

/-- A tower level together with its redesigned Fay data. -/
structure FayLevel2 (g d : ℕ) where
  L : TowerLevel g d
  T : TowerFay2 L

variable (hB : ∀ d, TorusArcResidual d) (hR : StepResiduals)

/-- The synchronized plumbing parameter of a level. -/
def FayLevel2.param {g d : ℕ} (F : FayLevel2 g (d + 1)) : Parameter :=
  stepParam F.L F.T.toTowerFay (stepIndex2 hR F.L F.T)

/-- **The next level**: plumbing at the synchronized parameter. -/
def FayLevel2.next {g d : ℕ} (F : FayLevel2 g (d + 1)) : FayLevel2 (g + 1) d :=
  ⟨F.L.step (F.param hR), next2 hR F.L F.T⟩

/-- **The synchronized redesigned tower**: level `j` with `r` reserved pairs left. -/
def syncLevel2 : (j r : ℕ) → FayLevel2 (1 + j) r
  | 0, r => ⟨torusLevel r, torusFay2 r (hB r)⟩
  | j + 1, r => (syncLevel2 j (r + 1)).next hR

theorem syncLevel2_zero (r : ℕ) : syncLevel2 hB hR 0 r = ⟨torusLevel r, torusFay2 r (hB r)⟩ :=
  rfl

theorem syncLevel2_succ (j r : ℕ) :
    syncLevel2 hB hR (j + 1) r = (syncLevel2 hB hR j (r + 1)).next hR := rfl

/-- The synchronized pair of a level. -/
def fayLevelPair2 {g d : ℕ} (F : FayLevel2 g (d + 1)) (n : ℕ) (hn : g = n) :
    GeometricPairData n :=
  levelPair F.L (F.param hR) F.T.toTowerFay (F.next hR).T.toTowerFay n hn

/-- **Its eventual Fay data**: both fibre markings from `eventualFibreMarkings2`. -/
def fayLevelPairFay2 {g d : ℕ} (F : FayLevel2 g (d + 1)) (n : ℕ) (hn : g = n) :
    FayPairDataEv (fayLevelPair2 hR F n hn) :=
  levelPairFay F.L (F.param hR) F.T.toTowerFay (F.next hR).T.toTowerFay n hn
    (eventualFibreMarkings2 hR.neck hR.periods hR.analytic F.L F.T)
    (eventualFibreMarkings2 hR.neck hR.periods hR.analytic (F.next hR).L (F.next hR).T)

/-- **The synchronized supply of pairs of the redesigned tower.** -/
def pairNSync2 : ∀ n, GeometricPairData n
  | 0 => pairZeroSync pairZeroN₀
  | n + 1 => fayLevelPair2 hR (syncLevel2 hB hR n 1) (n + 1) (by omega)

/-- The synchronized supply. -/
def towerSupplySync2 : SupplyOfPairs where
  geom := pairNSync2 hB hR

/-- **`FayBaseDataEv` of the synchronized supply of the redesigned tower**, from the torus arc
residual and the step residuals only. -/
def towerFayBaseDataEv2 : FayBaseDataEv (towerSupplySync2 hB hR) where
  fay
    | 0 => pairZeroSyncFay pairZeroSyncFayCore_I₁Prop_holds pairZeroSyncFayCore_I₀Prop
    | n + 1 => fayLevelPairFay2 hR (syncLevel2 hB hR n 1) (n + 1) (by omega)

/-- **The reduction of `FayBaseDataEv` to the residuals of the redesigned tower.** -/
theorem nonempty_towerFayBaseDataEv2 (hB : ∀ d, TorusArcResidual d) (hR : StepResiduals) :
    ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S) :=
  ⟨towerSupplySync2 hB hR, ⟨towerFayBaseDataEv2 hB hR⟩⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2
