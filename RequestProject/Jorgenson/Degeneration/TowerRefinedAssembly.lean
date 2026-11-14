module

public import RequestProject.Jorgenson.Degeneration.TowerRefinedStep
public import RequestProject.Jorgenson.Degeneration.TowerFayFinalAssembly
public import RequestProject.Jorgenson.ThetaC5.RefinedTorus

/-!
# The refined route-D tower and its supply

The bottom level `torusFayLevel3 r` is good (`torusGood`): its period matrix is `Ωt (towerB r)`
(purely imaginary, so `θ(0, Ω) > 0`, `riemannTheta_zero_ne_zero_of_re_eq_zero`) and its spin
structure `torusSpinR … true true` has `h⁰ = 0` (`ThetaC5.torusSpinR_h0`). Goodness is carried
up the tower by `GoodLevel.next` (the refined step index of `TowerRefinedStep`).

* `torusGoodLevel r : GoodLevel 1 r`;
* **`syncLevelR E j r : GoodLevel (1 + j) r`** (the refined synchronized tower for an extra
  eventual predicate `E`);
* `goodPair`, `goodPairFay` (as `fayLevelPair3`, `fayLevelPairFay3`);
* **`towerSupplyR' E : SupplyOfPairs`**, **`towerFayR' E : FayBaseDataEv (towerSupplyR' E)`**
  (pair 0: `pairZeroSync pairZeroN₀`, unchanged; pair `n + 1`: the pair of the good level `n`);
* **`towerSupplyR`**, **`towerFayR`**: the case `E = Extra.none`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerRefined

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.PairZero ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay3
open ArithCoh.Jorgenson.Degeneration.TowerDual ArithCoh.Jorgenson.Degeneration.TowerFayFinal
open ArithCoh.Jorgenson.Degeneration.FayBaseTate

/-! ### The bottom level is good -/

theorem torus_periodMatrix (r : ℕ) :
    ArithCoh.Theta.periodMatrix (torusLevel r).S (torusFay3 r).mB = Ωt (towerB r) :=
  towerTorusMarkingQ_periodMatrix (towerB r) (towerB_pos r) r

/-- **The bottom level is good**: `θ(0, i·(r + 2)) > 0` and `h⁰ = 0` of the even spin
structure `(true, true)` on the extended atlas. -/
theorem torusGood (r : ℕ) : BaseGood (torusLevel r) (torusFay3 r).toTowerFay :=
  ⟨ThetaC5.riemannTheta_zero_ne_zero_of_re_eq_zero
      (ThetaC5.periodMatrix_im_posDef _ (TowerDualForms.towerFay3_genus _ (torusFay3 r)))
      (fun i j => by rw [torus_periodMatrix]; simp),
    ThetaC5.torusSpinR_h0 _ _ _ _⟩

/-- The bottom good level. -/
def torusGoodLevel (r : ℕ) : GoodLevel 1 r := ⟨torusFayLevel3 r, torusGood r⟩

/-! ### The refined tower -/

variable (E : Extra)

/-- **The refined synchronized route-D tower**: level `j` with `r` reserved pairs left. -/
def syncLevelR : (j r : ℕ) → GoodLevel (1 + j) r
  | 0, r => torusGoodLevel r
  | j + 1, r => (syncLevelR j (r + 1)).next E

theorem syncLevelR_zero (r : ℕ) : syncLevelR E 0 r = torusGoodLevel r := rfl

theorem syncLevelR_succ (j r : ℕ) : syncLevelR E (j + 1) r = (syncLevelR E j (r + 1)).next E :=
  rfl

/-- The synchronized pair of a good level (member 0: the level, member 1: the next level). -/
def goodPair {g d : ℕ} (G : GoodLevel g (d + 1)) (n : ℕ) (hn : g = n) : GeometricPairData n :=
  levelPair G.F.L (G.param E) G.F.T.toTowerFay (G.next E).F.T.toTowerFay n hn

/-- Its eventual Fay data. -/
def goodPairFay {g d : ℕ} (G : GoodLevel g (d + 1)) (n : ℕ) (hn : g = n) :
    FayPairDataEv (goodPair E G n hn) :=
  levelPairFay G.F.L (G.param E) G.F.T.toTowerFay (G.next E).F.T.toTowerFay n hn
    (eventualFibreMarkings3_proved G.F.L G.F.T)
    (eventualFibreMarkings3_proved (G.next E).F.L (G.next E).F.T)

/-- **The pairs of the refined tower.** -/
def pairNSyncR : ∀ n, GeometricPairData n
  | 0 => pairZeroSync pairZeroN₀
  | n + 1 => goodPair E (syncLevelR E n 1) (n + 1) (by omega)

/-- **The refined supply** (extra predicate `E`). -/
def towerSupplyR' : SupplyOfPairs where
  geom := pairNSyncR E

/-- **Its Fay data.** -/
def towerFayR' : FayBaseDataEv (towerSupplyR' E) where
  fay
    | 0 => pairZeroSyncFay pairZeroSyncFayCore_I₁Prop_holds pairZeroSyncFayCore_I₀Prop
    | n + 1 => goodPairFay E (syncLevelR E n 1) (n + 1) (by omega)

/-- **The refined supply** (no extra predicate). -/
abbrev towerSupplyR : SupplyOfPairs := towerSupplyR' Extra.none

/-- **Its Fay data.** -/
abbrev towerFayR : FayBaseDataEv towerSupplyR := towerFayR' Extra.none

end ArithCoh.Jorgenson.Degeneration.TowerRefined
