module

public import RequestProject.Jorgenson.Degeneration.TowerFayStep
public import RequestProject.Jorgenson.Degeneration.TowerFayBase

/-!
# The synchronized Fay tower and `FayBaseDataEv` of its supply

The fixed-parameter tower `towerLevel j r τs` of `PairTower` plumbs every level at the same
`τs`; the marking of a plumbed level comes from a `FibreMarkingInput` of the previous level, which
lives on the fibre at a *Codex parameter* `T.base.N.parameter m`. So we build the
**synchronized tower**, plumbing each level at the parameter chosen by its own Fay data:

* `FayLevel g d`: a level with its Fay data; `FayLevel.next` (plumb at `stepParam … stepIndex`);
* `syncLevel hB hS hM j r : FayLevel (1 + j) r`: `syncLevel 0 r = torusLevel r` with
  `torusLevelFay`, `syncLevel (j+1) r = (syncLevel j (r+1)).next`;
* `fayLevelPair F n hn : GeometricPairData n` (member 0 `F.L`, member 1 `F.next.L`, synchronized
  common parameters), with `fayLevelPairCore : FayPairDataEvCore` and `fayLevelPairFay`;
* `pairNSync : ∀ n, GeometricPairData n` (`pairNSync 0 = pairZeroSync pairZeroN₀`,
  `pairNSync (n+1) = fayLevelPair (syncLevel n 1)`), `towerSupplySync : SupplyOfPairs`;
* `towerFayCore n : FayPairDataEvCore (pairNSync n)`;
* **`towerFayBaseDataEv`** : `FayBaseDataEv towerSupplySync` from the residuals
  `TorusBaseResidual d` (all `d`), `SeedLift`, `MarkingLift` and pair 0's two eventual fibre
  markings.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.PairZero

/-- A tower level together with its Fay data. -/
structure FayLevel (g d : ℕ) where
  L : TowerLevel g d
  T : TowerFay L

variable (hB : ∀ d, TorusBaseResidual d) (hS : SeedLift) (hM : MarkingLift)

/-- The synchronized plumbing parameter of a Fay level. -/
def FayLevel.param {g d : ℕ} (F : FayLevel g (d + 1)) : Parameter :=
  stepParam F.L F.T (stepIndex hS hM F.L F.T)

/-- **The next Fay level**: plumbing at the synchronized parameter. -/
def FayLevel.next {g d : ℕ} (F : FayLevel g (d + 1)) : FayLevel (g + 1) d :=
  ⟨F.L.step (F.param hS hM), TowerFay.next hS hM F.L F.T⟩

/-- **The synchronized Fay tower**: level `j` with `r` reserved pairs left (genus `1 + j`). -/
def syncLevel : (j r : ℕ) → FayLevel (1 + j) r
  | 0, r => ⟨torusLevel r, torusLevelFay (hB r)⟩
  | j + 1, r => (syncLevel j (r + 1)).next hS hM

theorem syncLevel_zero (r : ℕ) : syncLevel hB hS hM 0 r = ⟨torusLevel r, torusLevelFay (hB r)⟩ :=
  rfl

theorem syncLevel_succ (j r : ℕ) :
    syncLevel hB hS hM (j + 1) r = (syncLevel hB hS hM j (r + 1)).next hS hM := rfl

/-- **The synchronized pair of a Fay level.** -/
def fayLevelPair {g d : ℕ} (F : FayLevel g (d + 1)) (n : ℕ) (hn : g = n) : GeometricPairData n :=
  levelPair F.L (F.param hS hM) F.T (F.next hS hM).T n hn

/-- Its core Fay data. -/
def fayLevelPairCore {g d : ℕ} (F : FayLevel g (d + 1)) (n : ℕ) (hn : g = n) :
    FayPairDataEvCore (fayLevelPair hS hM F n hn) :=
  levelPairCore F.L (F.param hS hM) F.T (F.next hS hM).T n hn

/-- **Its full eventual Fay data** (the fibre markings from `MarkingLift`). -/
def fayLevelPairFay {g d : ℕ} (F : FayLevel g (d + 1)) (n : ℕ) (hn : g = n) :
    FayPairDataEv (fayLevelPair hS hM F n hn) :=
  levelPairFay F.L (F.param hS hM) F.T (F.next hS hM).T n hn (hM F.L F.T)
    (hM (F.next hS hM).L (F.next hS hM).T)

/-- **The synchronized supply of pairs.** -/
def pairNSync : ∀ n, GeometricPairData n
  | 0 => pairZeroSync pairZeroN₀
  | n + 1 => fayLevelPair hS hM (syncLevel hB hS hM n 1) (n + 1) (by omega)

/-- The synchronized supply. -/
def towerSupplySync : SupplyOfPairs where
  geom := pairNSync hB hS hM

/-- **Core Fay data of every synchronized pair.** -/
def towerFayCore : ∀ n, FayPairDataEvCore (pairNSync hB hS hM n)
  | 0 => pairZeroSyncFayCore
  | n + 1 => fayLevelPairCore hS hM (syncLevel hB hS hM n 1) (n + 1) (by omega)

/-- **`FayBaseDataEv` of the synchronized supply**, from the residuals and pair 0's two eventual
fibre markings. -/
def towerFayBaseDataEv (h₁ : pairZeroSyncFayCore.I₁Prop) (h₀ : pairZeroSyncFayCore.I₀Prop) :
    FayBaseDataEv (towerSupplySync hB hS hM) where
  fay
    | 0 => pairZeroSyncFay h₁ h₀
    | n + 1 => fayLevelPairFay hS hM (syncLevel hB hS hM n 1) (n + 1) (by omega)

/-- **The reduction of `FayBaseDataEv` for the tower to the named residuals.** -/
theorem nonempty_towerFayBaseDataEv (hB : ∀ d, TorusBaseResidual d) (hS : SeedLift)
    (hM : MarkingLift) (h₁ : pairZeroSyncFayCore.I₁Prop) (h₀ : pairZeroSyncFayCore.I₀Prop) :
    ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S) :=
  ⟨towerSupplySync hB hS hM, ⟨towerFayBaseDataEv hB hS hM h₁ h₀⟩⟩

end ArithCoh.Jorgenson.Degeneration.PairTower
