module

public import RequestProject.Jorgenson.Degeneration.PairOneGenusTwoSpin

/-!
# The genus-2 Fay record `PairOneGenusTwoFay` of the (3,2) pair, up to the seed collection

At the parameter `p1τ m = pzN₁.parameter m`, all fields of `PairOneGenusTwoFay (p1τ m)` except the
seed collection `N₁` and its B-period data `P₁` are supplied:

* `mB₁ := p1MarkingOf m hb hβ hγ` (pair 0's four loops on the plumbed torus, read on `p1S₁`),
  from pair 0's residual genus-2 statements `PZ1AreaBasis m`, `PZ1LatticePeriods m` (period
  symmetry is pair 0's unconditional `pz1_periodSymm`) and the neck slope bound `hb` (eventual in
  `m`: `pz1_hb`);
* `ε₁ := 0`, `hε₁ := p1MarkingOf_spin`, `hb₁` trivial;
* `hΩ₁` from a period identification `P₁.oldPeriodMatrix = pz1Ω m`
  (`p1MarkingOf_periodMatrix`).

**`pairOneGenusTwoFayOf`** builds the record from `(N₁, P₁, hP)`; **`P1GenusTwoSeeds m`** is the
remaining (isolated) input: a normalized seed collection on the genus-2 base with its new marked
disks, fixed B-period data, and old period matrix `pz1Ω m`. The seed collection needs, for every
pole `w` on a small circle in each new marked disk, a normalized meromorphic differential on the
genus-2 surface with simple poles at `w` and at the disk centre (Cauchy kernels), and a
third-kind differential with residues `±1/(2πi)` at the two new marked points; there is no
existence theorem for such differentials on the plumbed genus-2 fibre in the repository.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.PairZero

attribute [local instance] pzCS pzMan

/-- **The genus-2 Fay record of the (3,2) pair** at `τs = p1τ m`, from a seed collection `N₁`
with B-period data `P₁` whose old period matrix is Codex's Fay B-period matrix `pz1Ω m`, and
pair 0's residual genus-2 statements. -/
def pairOneGenusTwoFayOf (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) (hβ : PZ1AreaBasis m)
    (hγ : PZ1LatticePeriods m) {r : ℝ} (hr : 1 / 4 < r) (hr1 : r < 1) (N₁ : P1Seeds (p1τ m))
    (P₁ : FixedBPeriodData N₁ r hr hr1) (hP : P₁.oldPeriodMatrix = pz1Ω m) :
    PairOneGenusTwoFay (p1τ m) where
  r₁ := r
  hr₁ := hr
  hr1₁ := hr1
  N₁ := N₁
  P₁ := P₁
  mB₁ := p1MarkingOf m hb hβ hγ
  hΩ₁ := hP.trans (p1MarkingOf_periodMatrix m hb hβ hγ).symm
  ε₁ := 0
  hε₁ := p1MarkingOf_spin m hb hβ hγ
  hb₁ := ⟨funext fun _ => by simp, funext fun _ => by simp⟩

/-- **The remaining genus-2 input**: a normalized Fay seed collection on the genus-2 base
`(p1B₁, p1S₁, p1E₁, p1E₂)` at `τs = p1τ m`, with fixed B-period data whose old period matrix is
`pz1Ω m`. -/
def P1GenusTwoSeeds (m : ℕ) : Prop :=
  ∃ (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) (N₁ : P1Seeds (p1τ m))
    (P₁ : FixedBPeriodData N₁ r hr hr1), P₁.oldPeriodMatrix = pz1Ω m

/-- **`PairOneGenusTwoFay (p1τ m)` is inhabited** given the genus-2 seed input and pair 0's
residual genus-2 statements at `m` (with the neck slope bound). -/
theorem pairOneGenusTwoFay_nonempty (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (hβ : PZ1AreaBasis m) (hγ : PZ1LatticePeriods m) (hN : P1GenusTwoSeeds m) :
    Nonempty (PairOneGenusTwoFay (p1τ m)) := by
  obtain ⟨r, hr, hr1, N₁, P₁, hP⟩ := hN
  exact ⟨pairOneGenusTwoFayOf m hb hβ hγ hr hr1 N₁ P₁ hP⟩

/-- For all large `m`, the same with the neck slope bound discharged (`pz1_hb`). -/
theorem pairOneGenusTwoFay_nonempty_eventually :
    ∀ᶠ m in atTop, PZ1AreaBasis m → PZ1LatticePeriods m → P1GenusTwoSeeds m →
      Nonempty (PairOneGenusTwoFay (p1τ m)) := by
  filter_upwards [pz1_hb] with m hb hβ hγ hN
  exact pairOneGenusTwoFay_nonempty m hb hβ hγ hN

end ArithCoh.Jorgenson.Degeneration.PairOne
