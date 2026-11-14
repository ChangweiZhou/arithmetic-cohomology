module

public import RequestProject.Jorgenson.Degeneration.PairTower
public import RequestProject.Jorgenson.Degeneration.PairZeroSyncFay

/-!
# Fay data along the plumbing tower: the data of one level, synchronization, the pair core

* `SeedFay S R r₁ r₂ Ω`: Fay seed data of a surface (atlas `S`) w.r.t. one chosen marked pair `R`
  (indices `r₁ r₂`): a normalized seed collection, a fixed normalized first-kind basis for its
  A-cycles, fixed B-period data with old period matrix `Ω`.
* `TowerFay L` (`L : TowerLevel g d`): a marking `mB` of `L.S` with spin characteristic `0` for
  `L.Q`, seed data for the marked pair `L.B` (`base`) and for every reserved pair `L.res k`
  (`res k`) — all with the period matrix of `mB`.
* `syncTauOf N₀ N₁`: common parameters (a tail of `parameterValue`) synchronizing two arbitrary
  seed collections (`syncTauOf_hτ₁`, `syncTauOf_hτ₀`).
* `levelPair L τs F₀ F₁ hn : GeometricPairData n`: the pair of `L` (member 0 `L`, member 1
  `L.step τs`) with synchronized common parameters; `levelPairCore … : FayPairDataEvCore` from
  `TowerFay L` and `TowerFay (L.step τs)`.
* `levelPair_I₀Prop_iff` / `levelPair_I₁Prop_iff`: the eventual fibre markings of the pair are
  eventual `FibreMarkingInput`s with **zero** plumbed spin characteristic.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

/-! ### Seed data w.r.t. one marked pair -/

section Seed

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Fay seed data of a surface w.r.t. one marked pair** `R` (atlas indices `r₁ r₂`) with
prescribed fixed period matrix `Ω`: Codex's normalized seed collection, a fixed normalized
first-kind basis for its old A-cycles, and fixed B-period data with old period matrix `Ω`. -/
structure SeedFay (S : FiniteHolAtlas X) (R : BaseCharts X) (r₁ r₂ : S.ι)
    (Ω : Matrix ι ι ℂ) where
  N : NormalizedSeedCollection (ι := ι) R S r₁ r₂
  F : FixedNormalizedFirstKindBasis R S r₁ r₂ N.oldSegments N.oldA
  r : ℝ
  hr : 1 / 4 < r
  hr1 : r < 1
  P : FixedBPeriodData N r hr hr1
  hΩ : P.oldPeriodMatrix = Ω

end Seed

/-! ### The Fay data of a level -/

/-- **The Fay data of a tower level**: a marking of `L.S` with spin characteristic `0` for the
spin atlas `L.Q`, and seed data (with this marking) for the marked pair `L.B` and for every
reserved pair `L.res k`. -/
structure TowerFay {g d : ℕ} (L : TowerLevel g d) where
  mB : ArithCoh.Theta.SymplecticMarking L.S L.ι
  hε : ArithCoh.Theta.IsSpinCharacteristic L.S mB (spinCocycle L.Q) (spinData_spinCocycle L.Q)
    (0 : ArithCoh.Theta.HalfChar L.ι)
  base : SeedFay L.S L.B L.e₁ L.e₂ (ArithCoh.Theta.periodMatrix L.S mB)
  res : ∀ k, SeedFay L.S (L.res k).R (L.res k).r₁ (L.res k).r₂ (ArithCoh.Theta.periodMatrix L.S mB)

/-! ### Synchronized common parameters for two arbitrary seed collections -/

section Sync

variable {X₀ X₁ : Type} [TopologicalSpace X₀] [T2Space X₀] [TopologicalSpace X₁] [T2Space X₁]
variable {ι₀ ι₁ : Type} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
variable {B₀ : BaseCharts X₀} {S₀ : FiniteHolAtlas X₀} {e₁₀ e₂₀ : S₀.ι}
variable {B₁ : BaseCharts X₁} {S₁ : FiniteHolAtlas X₁} {e₁₁ e₂₁ : S₁.ι}
variable (N₀ : NormalizedSeedCollection (ι := ι₀) B₀ S₀ e₁₀ e₂₀)
  (N₁ : NormalizedSeedCollection (ι := ι₁) B₁ S₁ e₁₁ e₂₁)

/-- The synchronized cutoff `max c₀ c₁`. -/
def syncCutoffOf : ℕ :=
  max (commonCutoff (PairZero.nseedRegions N₀)) (commonCutoff (PairZero.nseedRegions N₁))

/-- Index shift of member 1. -/
def syncK₁Of : ℕ := syncCutoffOf N₀ N₁ - commonCutoff (PairZero.nseedRegions N₁)

/-- Index shift of member 0. -/
def syncK₀Of : ℕ := syncCutoffOf N₀ N₁ - commonCutoff (PairZero.nseedRegions N₀)

/-- **The synchronized common parameters**: a tail of the parameters of `N₁`. -/
def syncTauOf (n : ℕ) : Parameter := N₁.parameter (n + syncK₁Of N₀ N₁)

theorem syncTauOf_tendsto : Tendsto (fun n => (syncTauOf N₀ N₁ n).value) atTop (𝓝 0) :=
  (sequenceParameter_tendsto N₁.fixed).comp (tendsto_add_atTop_nat _)

theorem syncTauOf_hτ₁ : ∀ m, N₁.parameter (m + syncK₁Of N₀ N₁) = syncTauOf N₀ N₁ m :=
  fun _ => rfl

theorem syncTauOf_hτ₀ : ∀ m, N₀.parameter (m + syncK₀Of N₀ N₁) = syncTauOf N₀ N₁ m := by
  intro m
  rw [PairZero.parameter_eq_iff]
  change (N₀.parameter _).value = (N₁.parameter _).value
  rw [PairZero.nseed_parameter_value, PairZero.nseed_parameter_value]
  congr 1
  have h0 := le_max_left (commonCutoff (PairZero.nseedRegions N₀))
    (commonCutoff (PairZero.nseedRegions N₁))
  have h1 := le_max_right (commonCutoff (PairZero.nseedRegions N₀))
    (commonCutoff (PairZero.nseedRegions N₁))
  simp only [syncK₀Of, syncK₁Of, syncCutoffOf] at h0 h1 ⊢
  omega

end Sync

/-! ### The synchronized pair of a level and its core -/

variable {g d : ℕ}

/-- **The synchronized pair of a level** `L` (member 0: `L`, member 1: `L.step τs`), with common
parameters `syncTauOf` of the two base seed collections. -/
def levelPair (L : TowerLevel g (d + 1)) (τs : Parameter) (F₀ : TowerFay L)
    (F₁ : TowerFay (L.step τs)) (n : ℕ) (hn : g = n) : GeometricPairData n where
  X₁ := (L.step τs).X
  X₀ := L.X
  ι₁ := (L.step τs).ι
  ι₀ := L.ι
  pair := L.toPair τs (syncTauOf F₀.base.N F₁.base.N) (syncTauOf_tendsto _ _)
  card₁ := by rw [(L.step τs).card]; omega
  card₀ := by rw [L.card]; omega

theorem levelPair_pair (L : TowerLevel g (d + 1)) (τs : Parameter) (F₀ : TowerFay L)
    (F₁ : TowerFay (L.step τs)) (n : ℕ) (hn : g = n) :
    (levelPair L τs F₀ F₁ n hn).pair =
      L.toPair τs (syncTauOf F₀.base.N F₁.base.N) (syncTauOf_tendsto _ _) := rfl

theorem zero_halfChar_val {κ : Type} (i : κ) :
    (fun i => ((((0 : ArithCoh.Theta.HalfChar κ).1 i).val : ℝ)) / 2) i = 0 ∧
      (fun i => ((((0 : ArithCoh.Theta.HalfChar κ).2 i).val : ℝ)) / 2) i = 0 := by
  simp

theorem zero_eq_halfChar_zero {κ : Type} :
    (0 : κ → ℝ) = (fun i => ((((0 : ArithCoh.Theta.HalfChar κ).1 i).val : ℝ)) / 2) ∧
      (0 : κ → ℝ) = (fun i => ((((0 : ArithCoh.Theta.HalfChar κ).2 i).val : ℝ)) / 2) :=
  ⟨funext fun i => (zero_halfChar_val i).1.symm, funext fun i => (zero_halfChar_val i).2.symm⟩

/-- **The core Fay data of the synchronized pair of a level**, from the Fay data of `L` and of
`L.step τs` (both with zero spin characteristic). -/
def levelPairCore (L : TowerLevel g (d + 1)) (τs : Parameter) (F₀ : TowerFay L)
    (F₁ : TowerFay (L.step τs)) (n : ℕ) (hn : g = n) :
    FayPairDataEvCore (levelPair L τs F₀ F₁ n hn) where
  r₁ := F₁.base.r
  hr₁ := F₁.base.hr
  hr1₁ := F₁.base.hr1
  N₁ := F₁.base.N
  P₁ := F₁.base.P
  k₁ := syncK₁Of F₀.base.N F₁.base.N
  hτ₁ := syncTauOf_hτ₁ F₀.base.N F₁.base.N
  mB₁ := F₁.mB
  hΩ₁ := F₁.base.hΩ
  ε₁ := 0
  hε₁ := F₁.hε
  hb₁ := zero_eq_halfChar_zero
  r₀ := F₀.base.r
  hr₀ := F₀.base.hr
  hr1₀ := F₀.base.hr1
  N₀ := F₀.base.N
  P₀ := F₀.base.P
  k₀ := syncK₀Of F₀.base.N F₁.base.N
  hτ₀ := syncTauOf_hτ₀ F₀.base.N F₁.base.N
  mB₀ := F₀.mB
  hΩ₀ := F₀.base.hΩ
  ε₀ := 0
  hε₀ := F₀.hε
  hb₀ := zero_eq_halfChar_zero

/-! ### The eventual fibre markings of a level -/

/-- `Sum.elim 0 0 = c/2` (both components) iff `c = 0`. -/
theorem sumElim_zero_eq_iff {κ : Type} (c : ArithCoh.Theta.HalfChar (κ ⊕ Unit)) :
    ((Sum.elim 0 0 : κ ⊕ Unit → ℝ) = (fun j => ((c.1 j).val : ℝ) / 2) ∧
      (Sum.elim 0 0 : κ ⊕ Unit → ℝ) = (fun j => ((c.2 j).val : ℝ) / 2)) ↔ c = 0 := by
  have key : ∀ x : ZMod 2, (0 : ℝ) = ((x.val : ℝ)) / 2 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have : (x.val : ℝ) = 0 := by linarith
      have hv : x.val = 0 := by exact_mod_cast this
      exact (ZMod.val_eq_zero x).mp hv
    · rintro rfl; simp
  have e : ∀ j : κ ⊕ Unit, (Sum.elim 0 0 : κ ⊕ Unit → ℝ) j = 0 := by
    intro j; cases j <;> rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have := congrFun h1 j; rw [e] at this; exact (key _).mp this
    · have := congrFun h2 j; rw [e] at this; exact (key _).mp this
  · rintro rfl
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;> rw [e] <;> simp

/-- **The eventual zero-characteristic fibre markings of a level** (w.r.t. its base seed data):
eventually in `m`, a `FibreMarkingInput` at index `m` whose plumbed spin characteristic is `0`. -/
def EventualFibreMarkings {g' d' : ℕ} (L : TowerLevel g' d') (F : TowerFay L) : Prop :=
  ∀ᶠ m in atTop, ∃ I : FibreMarkingInput L.hcharts L.he₁ L.he₂ F.base.N F.base.P F.mB m,
    I.char L.Q = 0

/-- The member-0 eventual fibre markings of `levelPair` are those of `L`. -/
theorem levelPair_I₀Prop_iff (L : TowerLevel g (d + 1)) (τs : Parameter) (F₀ : TowerFay L)
    (F₁ : TowerFay (L.step τs)) (n : ℕ) (hn : g = n) :
    (levelPairCore L τs F₀ F₁ n hn).I₀Prop ↔ EventualFibreMarkings L F₀ := by
  unfold FayPairDataEvCore.I₀Prop EventualFibreMarkings
  refine Filter.eventually_congr (Eventually.of_forall fun m => ?_)
  exact exists_congr fun I => sumElim_zero_eq_iff (I.char L.Q)

/-- The member-1 eventual fibre markings of `levelPair` are those of `L.step τs`. -/
theorem levelPair_I₁Prop_iff (L : TowerLevel g (d + 1)) (τs : Parameter) (F₀ : TowerFay L)
    (F₁ : TowerFay (L.step τs)) (n : ℕ) (hn : g = n) :
    (levelPairCore L τs F₀ F₁ n hn).I₁Prop ↔ EventualFibreMarkings (L.step τs) F₁ := by
  unfold FayPairDataEvCore.I₁Prop EventualFibreMarkings
  refine Filter.eventually_congr (Eventually.of_forall fun m => ?_)
  exact exists_congr fun I => sumElim_zero_eq_iff (I.char (L.step τs).Q)

/-- **`FayPairDataEv` of the synchronized pair of a level** from the eventual fibre markings of
both members. -/
def levelPairFay (L : TowerLevel g (d + 1)) (τs : Parameter) (F₀ : TowerFay L)
    (F₁ : TowerFay (L.step τs)) (n : ℕ) (hn : g = n) (h₀ : EventualFibreMarkings L F₀)
    (h₁ : EventualFibreMarkings (L.step τs) F₁) : FayPairDataEv (levelPair L τs F₀ F₁ n hn) :=
  (levelPairCore L τs F₀ F₁ n hn).toEv ((levelPair_I₁Prop_iff L τs F₀ F₁ n hn).mpr h₁)
    ((levelPair_I₀Prop_iff L τs F₀ F₁ n hn).mpr h₀)

end ArithCoh.Jorgenson.Degeneration.PairTower
