module

public import RequestProject.Jorgenson.Degeneration.PairTowerTorus
public import RequestProject.Jorgenson.Degeneration.PairTowerStep
public import RequestProject.Jorgenson.Degeneration.PairZeroPair

/-!
# `GeometricPairData n` for every `n`: the iterated-plumbing tower over the flat torus

* `torusLevel d : TowerLevel 1 d`: the flat torus of height `b = d + 2` with marked charts
  `torusBase b`, atlas `torusAtlasR b d` (with `d` reserved pairs), flat metric, even spin
  structure `torusSpinR b d true true`, rank `Unit`.
* `towerLevel j r τs : TowerLevel (1 + j) r`: the torus with `r + j` reserved pairs, plumbed `j`
  times at the fixed parameter `τs` (each time at the next reserved pair); a compact connected
  Riemann surface of genus `j + 1` with `r` reserved pairs left.
  `towerLevel_succ : towerLevel (j + 1) r τs = (towerLevel j (r + 1) τs).step τs`.
* `pairTowerAt n τs τ hτ : GeometricPairData (n + 1)`: the pair of `towerLevel n 1 τs`
  (member 0: `towerLevel n 1 τs`, genus `n + 1`; member 1: its fixed fibre
  `(towerLevel n 1 τs).step τs`, genus `n + 2`), common parameters `τ → 0`.
* `pairN : ∀ n, GeometricPairData n`: `pairN 0 = PairZero.pairZero` (flat torus, `P¹`),
  `pairN (n + 1) = pairTowerAt n (pairZeroTau 0) pairZeroTau _`.
* `towerSupply : SupplyOfPairs` with `towerSupply.geom = pairN`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.Degeneration.GeometricPair

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

/-! ### The bottom of the tower -/

/-- The torus height used for `d` reserved pairs. -/
def towerB (d : ℕ) : ℝ := d + 2

theorem towerB_pos (d : ℕ) : 0 < towerB d := by unfold towerB; positivity

theorem towerB_le (d : ℕ) : (d : ℝ) + 2 ≤ towerB d := le_rfl

/-- **The bottom level**: the marked flat torus of height `d + 2` with `d` reserved pairs. -/
def torusLevel (d : ℕ) : TowerLevel 1 d where
  X := FlatTorus
  cs := torusChartedSpace (towerB d) (towerB_pos d)
  man := torusIsManifold (towerB d) (towerB_pos d)
  ι := Unit
  card := rfl
  B := torusBase (towerB d) (towerB_pos d)
  S := torusAtlasR (towerB d) (towerB_pos d) d
  hcharts := torusAtlasR_mem (towerB d) (towerB_pos d) d
  e₁ := Sum.inl markedFirst
  e₂ := Sum.inl markedSecond
  he₁ := rfl
  he₂ := rfl
  A := torusBaseMetric (towerB d) (towerB_pos d)
  Q := torusSpinR (towerB d) (towerB_pos d) d true true
  res := torusReservedR (towerB d) (towerB_pos d) (towerB_le d)
  res_pairwise _ _ hkl := torusReservedR_pairwise (towerB d) (towerB_pos d) (towerB_le d) hkl
  res_matched := torusReservedR_matched (towerB d) (towerB_pos d) (towerB_le d)

theorem torusLevel_castD {d d' : ℕ} (h : d = d') : (torusLevel d).castD h = torusLevel d' := by
  subst h; rfl

/-! ### The levels -/

/-- **Level `j` of the tower with `r` reserved pairs left**: the torus with `r + j` reserved
pairs plumbed `j` times at `τs` (genus `j + 1`). -/
def towerLevel (j r : ℕ) (τs : Parameter) : TowerLevel (1 + j) r :=
  TowerLevel.iterate j (torusLevel (r + j)) τs

theorem towerLevel_zero (r : ℕ) (τs : Parameter) : towerLevel 0 r τs = torusLevel r := rfl

/-- **The inductive step**: level `j + 1` is the fixed fibre of level `j` (with one more
reserved pair). -/
theorem towerLevel_succ (j r : ℕ) (τs : Parameter) :
    towerLevel (j + 1) r τs = (towerLevel j (r + 1) τs).step τs := by
  unfold towerLevel
  rw [TowerLevel.iterate_succ, torusLevel_castD]

/-! ### The pairs -/

open ArithCoh.Jorgenson.ForwardJorgensonM0

/-- **The geometric pair of genera `(n + 3, n + 2)`** over the bases `(towerLevel n 1 τs).step τs`
(genus `n + 2`) and `towerLevel n 1 τs` (genus `n + 1`), common parameters `τ → 0`. -/
def pairTowerAt (n : ℕ) (τs : Parameter) (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) : GeometricPairData (n + 1) where
  X₁ := ((towerLevel n 1 τs).step τs).X
  X₀ := (towerLevel n 1 τs).X
  ι₁ := ((towerLevel n 1 τs).step τs).ι
  ι₀ := (towerLevel n 1 τs).ι
  pair := (towerLevel n 1 τs).toPair τs τ hτ
  card₁ := by rw [((towerLevel n 1 τs).step τs).card]; omega
  card₀ := by rw [(towerLevel n 1 τs).card]; omega

theorem pairTowerAt_pair (n : ℕ) (τs : Parameter) (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) :
    (pairTowerAt n τs τ hτ).pair = (towerLevel n 1 τs).toPair τs τ hτ := rfl

theorem pairTowerAt_characteristicMatching (n : ℕ) (τs : Parameter) (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) :
    (pairTowerAt n τs τ hτ).pair.CharacteristicMatching :=
  TowerLevel.toPair_characteristicMatching _ _ _ _

theorem pairTowerAt_zeroBaseCharacteristic (n : ℕ) (τs : Parameter) (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) :
    (pairTowerAt n τs τ hτ).pair.ZeroBaseCharacteristic :=
  TowerLevel.toPair_zeroBaseCharacteristic _ _ _ _

/-- **`GeometricPairData n` for every `n`.** -/
def pairN : ∀ n, GeometricPairData n
  | 0 => pairZero
  | n + 1 => pairTowerAt n (pairZeroTau 0) pairZeroTau pairZeroTau_tendsto

theorem pairN_zero : pairN 0 = pairZero := rfl

theorem pairN_succ (n : ℕ) :
    pairN (n + 1) = pairTowerAt n (pairZeroTau 0) pairZeroTau pairZeroTau_tendsto := rfl

/-- **The supply of pairs** given by the tower. -/
def towerSupply : SupplyOfPairs where
  geom := pairN

theorem towerSupply_geom : towerSupply.geom = pairN := rfl

end ArithCoh.Jorgenson.Degeneration.PairTower
