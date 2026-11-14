module

public import RequestProject.Jorgenson.Degeneration.PairOneTorusAtlas
public import RequestProject.Jorgenson.Degeneration.PairZeroFay

/-!
# An inhabitant of `GeometricPairData 1`: the (3,2) pair (plumbed torus, flat torus)

## The construction (plan)

* **Member 0** (genus-1 base `X₀ = FlatTorus`, plumbed to genus 2): *literally* member 1 of the
  (2,1) pair `PairZero.pairZeroAt true true …`: marked charts `torusBase 1`, atlas
  `torusBaseAtlas 1` (indices `markedFirst`, `markedSecond`), background metric `pzA₁ =
  torusBaseMetric 1` (flat, `ε²` on the marked disks), spin `torusMarkedSpin 1 true true`, zero
  base characteristic, fibre characteristic `Sum.elim 0 0`. So every member-0 Fay field of the
  (3,2) pair is the corresponding member-1 field of the (2,1) pair, and the genus-1 base is a
  marked flat torus (`GenusOneModel`, `PairOneFay`).
* **Member 1** (genus-2 base `X₁ = Fiber (torusBase 1) τs`, a *fixed* plumbing fibre of the
  torus, `τs` arbitrary): the torus is given the extended atlas `torusAtlas4 1`
  (`PairOneTorusAtlas`: two more reserved charts around `1/2 + i/4`, `1 + i/4`, disjoint from the
  old marked domains). Then (iterated plumbing, `IteratedPlumbingBase`, exactly the member-1 data
  of `IteratedPlumbing.closurePair`, but with the extended atlas):
  - marked charts `secondLevelCharts τs (torusReserved 1)` (the reserved pair read on the fibre,
    away from the old neck);
  - atlas Codex's `plumbingDifferentialAtlas (torusBase 1) τs (torusAtlas4 1)`, all of whose
    charts are in the maximal atlas (`plumbingDifferentialAtlas_charts`); marked indices
    `inl reservedFirst`, `inl reservedSecond` (`he = rfl`);
  - background metric `fibreBaseMetric` (the grafted metric of the first plumbing, read on all
    charts); on the new marked disks it is the flat torus metric `ε²`
    (`fibreBaseMetric_secondLevel_first`);
  - spin structure Codex's `plumbingSpinAtlas` of `torusSpin4 1 true true` (`fibreSpin`).
* **Matched disks**: `secondLevel_matchedMarkedDisks_base` with `torusReserved_matched` (both
  weights are `ε²`).
* **Common parameters** `τ → 0`: arbitrary (`pairOneAt`), or synchronized (`pairOneSync τs N₁`)
  as a tail of the torus seed parameters such that `hτ₁` (for any genus-2 seed collection `N₁` on
  the member-1 base) and `hτ₀` (for `N₀ = pairZero_N₁`) both hold
  (`pairOneSync_hτ₁`, `pairOneSync_hτ₀`).
* Characteristics: zero base characteristics, fibre characteristics extended by `0`
  (`CharacteristicMatching`, `ZeroBaseCharacteristic`).

## Main definitions

* `pairOneAt τs τ hτ : GeometricOneNodePair (Fiber (torusBase 1) τs) FlatTorus (Unit ⊕ Unit) Unit`;
* `pairOneSync τs N₁ : GeometricPairData 1`, `pairOne : GeometricPairData 1` (with `τs` the first
  torus parameter, common parameters those of `torusSeeds 1`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

attribute [local instance] pzCS pzMan

/-! ### The genus-2 base -/

/-- The old first marked chart of the torus, in the maximal atlas. -/
theorem p1HF : (torusBase 1 one_pos).first ∈ complexGroupoid.maximalAtlas FlatTorus :=
  torusAtlas4_mem 1 one_pos (.inl markedFirst)

theorem p1HS : (torusBase 1 one_pos).second ∈ complexGroupoid.maximalAtlas FlatTorus :=
  torusAtlas4_mem 1 one_pos (.inl markedSecond)

/-- The genus-2 base: the plumbing fibre `Fiber (torusBase 1) τs`. -/
abbrev P1Base (τs : Parameter) : Type := Fiber (torusBase 1 one_pos) τs

/-- Its charted space (Codex's `fiberChartedSpace`). -/
abbrev p1CS (τs : Parameter) : ChartedSpace ℂ (P1Base τs) := fiberChartedSpace _ τs

attribute [local instance] p1CS

/-- Its complex-manifold structure (Codex's `fiber_isManifold`). -/
theorem p1Man (τs : Parameter) : IsManifold complexModel ∞ (P1Base τs) :=
  fiber_isManifold (torusBase 1 one_pos) τs p1HF p1HS

attribute [local instance] p1Man

instance p1Compact (τs : Parameter) : CompactSpace (P1Base τs) := inferInstance
instance p1Connected (τs : Parameter) : ConnectedSpace (P1Base τs) := inferInstance
instance p1T2 (τs : Parameter) : T2Space (P1Base τs) := inferInstance

variable (τs : Parameter)

/-- The new marked charts: the reserved torus charts read on the fibre. -/
def p1B₁ : BaseCharts (P1Base τs) := secondLevelCharts τs (torusReserved 1 one_pos)

/-- The finite holomorphic atlas of the genus-2 base (Codex's differential atlas of the
extended torus atlas). -/
def p1S₁ : FiniteHolAtlas (P1Base τs) :=
  plumbingDifferentialAtlas (torusBase 1 one_pos) τs (torusAtlas4 1 one_pos)
    (torusAtlas4_mem 1 one_pos) p1HF p1HS

theorem p1Hcharts₁ : ∀ i, (p1S₁ τs).chart i ∈ complexGroupoid.maximalAtlas (P1Base τs) :=
  plumbingDifferentialAtlas_charts (torusBase 1 one_pos) τs p1HF p1HS (torusAtlas4 1 one_pos)
    (torusAtlas4_mem 1 one_pos)

/-- The marked indices of the genus-2 base. -/
abbrev p1E₁ : (p1S₁ τs).ι := Sum.inl reservedFirst
abbrev p1E₂ : (p1S₁ τs).ι := Sum.inl reservedSecond

theorem p1He₁ : (p1S₁ τs).chart (p1E₁ τs) = (p1B₁ τs).first := rfl
theorem p1He₂ : (p1S₁ τs).chart (p1E₂ τs) = (p1B₁ τs).second := rfl

/-- The background metric of the genus-2 base: the grafted metric of the first plumbing. -/
def p1A₁ : AtlasMetric (baseMetricChart (X := P1Base τs)) :=
  fibreBaseMetric (torusBase 1 one_pos) τs p1HF p1HS pzA₁

/-- The spin structure of the genus-2 base: Codex's plumbed spin structure of the even flat spin
structure `torusSpin4 1 true true`. -/
def p1Q₁ : SpinAtlas (p1S₁ τs) :=
  fibreSpin (B := torusBase 1 one_pos) τs (torusSpin4 1 one_pos true true) (.inl markedFirst) (.inl markedSecond) rfl rfl
    (torusAtlas4_mem 1 one_pos)

/-- On the new marked disks the background metric of the genus-2 base is the flat torus metric
`ε²`. -/
theorem p1A₁_first {z : ℂ} (hz : z ∈ (torusReservedBase 1 one_pos).first.target) :
    (p1A₁ τs).weight ⟨(p1B₁ τs).first, (p1He₁ τs) ▸ p1Hcharts₁ τs (p1E₁ τs)⟩ z =
      Complex.normSq (eps 1 : ℂ) :=
  (fibreBaseMetric_secondLevel_first τs p1HF p1HS (torusAtlas4_mem 1 one_pos) pzA₁
    (torusReserved 1 one_pos) hz).trans
    (torusBaseMetric_reserved 1 one_pos reservedFirst (Or.inl rfl) hz)

theorem p1A₁_second {z : ℂ} (hz : z ∈ (torusReservedBase 1 one_pos).second.target) :
    (p1A₁ τs).weight ⟨(p1B₁ τs).second, (p1He₂ τs) ▸ p1Hcharts₁ τs (p1E₂ τs)⟩ z =
      Complex.normSq (eps 1 : ℂ) :=
  (fibreBaseMetric_secondLevel_second τs p1HF p1HS (torusAtlas4_mem 1 one_pos) pzA₁
    (torusReserved 1 one_pos) hz).trans
    (torusBaseMetric_reserved 1 one_pos reservedSecond (Or.inr rfl) hz)

/-- The new marked disks of the genus-2 base avoid the old neck. -/
theorem p1B₁_first_disjoint_neck :
    Disjoint (p1B₁ τs).first.source (Set.range (neckInclusion (torusBase 1 one_pos) τs)) :=
  secondLevel_first_disjoint_neck τs (torusReserved 1 one_pos)

theorem p1B₁_second_disjoint_neck :
    Disjoint (p1B₁ τs).second.source (Set.range (neckInclusion (torusBase 1 one_pos) τs)) :=
  secondLevel_second_disjoint_neck τs (torusReserved 1 one_pos)

/-- **Isometric collars** for the (genus-2, torus) bases. -/
theorem pairOne_matched :
    CitedInputs.MatchedMarkedDisks (p1B₁ τs) ((p1He₁ τs) ▸ p1Hcharts₁ τs (p1E₁ τs))
      ((p1He₂ τs) ▸ p1Hcharts₁ τs (p1E₂ τs)) (p1A₁ τs)
      (torusBase 1 one_pos) (torusBaseAtlas_mem 1 one_pos markedFirst)
      (torusBaseAtlas_mem 1 one_pos markedSecond) pzA₁ :=
  secondLevel_matchedMarkedDisks_base (torusAtlas4_mem 1 one_pos) p1HF p1HS pzA₁
    (torusReserved 1 one_pos) τs (torusBase 1 one_pos) (torusBaseAtlas_mem 1 one_pos markedFirst)
    (torusBaseAtlas_mem 1 one_pos markedSecond) pzA₁ (torusReserved_matched 1 one_pos)

/-! ### The pair -/

/-- **The (3,2) geometric pair** (genus-2 plumbed torus `Fiber (torusBase 1) τs`, flat torus),
for any common parameters `τ → 0`; zero base characteristics, fibre characteristics extended by
`0`. Member 0 is member 1 of the (2,1) pair. -/
def pairOneAt (τ : ℕ → Parameter) (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0)) :
    GeometricOneNodePair (P1Base τs) FlatTorus (Unit ⊕ Unit) Unit where
  B₁ := p1B₁ τs
  S₁ := p1S₁ τs
  hcharts₁ := p1Hcharts₁ τs
  e₁₁ := p1E₁ τs
  e₂₁ := p1E₂ τs
  he₁₁ := p1He₁ τs
  he₂₁ := p1He₂ τs
  A₁ := p1A₁ τs
  Q₁ := p1Q₁ τs
  baseα₁ := 0
  baseβ₁ := 0
  fibreα₁ := Sum.elim 0 0
  fibreβ₁ := Sum.elim 0 0
  B₀ := torusBase 1 one_pos
  S₀ := torusBaseAtlas 1 one_pos
  hcharts₀ := torusBaseAtlas_mem 1 one_pos
  e₁₀ := markedFirst
  e₂₀ := markedSecond
  he₁₀ := rfl
  he₂₀ := rfl
  A₀ := pzA₁
  Q₀ := torusMarkedSpin 1 one_pos true true
  baseα₀ := 0
  baseβ₀ := 0
  fibreα₀ := Sum.elim 0 0
  fibreβ₀ := Sum.elim 0 0
  τ := τ
  τ_tendsto := hτ
  matched := pairOne_matched τs

theorem pairOneAt_characteristicMatching (τ : ℕ → Parameter)
    (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0)) :
    (pairOneAt τs τ hτ).CharacteristicMatching :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem pairOneAt_zeroBaseCharacteristic (τ : ℕ → Parameter)
    (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0)) :
    (pairOneAt τs τ hτ).ZeroBaseCharacteristic :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Member 0 of the (3,2) pair is member 1 of the (2,1) pair** (all member data agree). -/
theorem pairOneAt_member₀ (τ : ℕ → Parameter) (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0)) :
    (pairOneAt τs τ hτ).B₀ = pairZeroPair.B₁ ∧ (pairOneAt τs τ hτ).S₀ = pairZeroPair.S₁ ∧
      (pairOneAt τs τ hτ).A₀ = pairZeroPair.A₁ ∧ (pairOneAt τs τ hτ).Q₀ = pairZeroPair.Q₁ ∧
      (pairOneAt τs τ hτ).baseα₀ = pairZeroPair.baseα₁ ∧
      (pairOneAt τs τ hτ).baseβ₀ = pairZeroPair.baseβ₁ ∧
      (pairOneAt τs τ hτ).fibreα₀ = pairZeroPair.fibreα₁ ∧
      (pairOneAt τs τ hτ).fibreβ₀ = pairZeroPair.fibreβ₁ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Synchronized common parameters -/

/-- The member-1 seed collections of the (3,2) pair (type of `N₁`). -/
abbrev P1Seeds : Type :=
  NormalizedSeedCollection (ι := Unit ⊕ Unit) (p1B₁ τs) (p1S₁ τs) (p1E₁ τs) (p1E₂ τs)

variable {τs}

/-- The synchronized cutoff `max c₁ c₀` (`c₀` the cutoff of the torus seeds). -/
def p1SyncCutoff (N₁ : P1Seeds τs) : ℕ :=
  max (commonCutoff (nseedRegions N₁)) (commonCutoff (nseedRegions pairZero_N₁))

/-- The synchronized common parameters: a tail of the torus parameters. -/
def p1SyncTau (N₁ : P1Seeds τs) (n : ℕ) : Parameter :=
  pairZero_N₁.parameter (n + (p1SyncCutoff N₁ - commonCutoff (nseedRegions pairZero_N₁)))

theorem p1SyncTau_tendsto (N₁ : P1Seeds τs) :
    Tendsto (fun n => (p1SyncTau N₁ n).value) atTop (𝓝 0) :=
  (sequenceParameter_tendsto pairZero_N₁.fixed).comp (tendsto_add_atTop_nat _)

/-- The member-0 shift `k₀`. -/
def p1SyncK₀ (N₁ : P1Seeds τs) : ℕ := p1SyncCutoff N₁ - commonCutoff (nseedRegions pairZero_N₁)

/-- The member-1 shift `k₁`. -/
def p1SyncK₁ (N₁ : P1Seeds τs) : ℕ := p1SyncCutoff N₁ - commonCutoff (nseedRegions N₁)

variable (τs)

/-- **`GeometricPairData 1` is inhabited**: the (genus 3, genus 2) pair over the bases
(plumbed torus `Fiber (torusBase 1) τs`, flat torus), with common parameters synchronized with a
member-1 seed collection `N₁`. -/
def pairOneSync (N₁ : P1Seeds τs) : ArithCoh.Jorgenson.ForwardJorgensonM0.GeometricPairData 1 where
  X₁ := P1Base τs
  X₀ := FlatTorus
  ι₁ := Unit ⊕ Unit
  ι₀ := Unit
  pair := pairOneAt τs (p1SyncTau N₁) (p1SyncTau_tendsto N₁)
  card₁ := rfl
  card₀ := rfl

/-- `hτ₀` for `N₀ = pairZero_N₁` (the torus seeds). -/
theorem pairOneSync_hτ₀ (N₁ : P1Seeds τs) :
    ∀ m, pairZero_N₁.parameter (m + p1SyncK₀ N₁) = (pairOneSync τs N₁).pair.τ m := fun _ => rfl

/-- `hτ₁` for the seed collection `N₁`. -/
theorem pairOneSync_hτ₁ (N₁ : P1Seeds τs) :
    ∀ m, N₁.parameter (m + p1SyncK₁ N₁) = (pairOneSync τs N₁).pair.τ m := by
  intro m
  rw [parameter_eq_iff]
  change (N₁.parameter _).value = (pairZero_N₁.parameter _).value
  rw [nseed_parameter_value, nseed_parameter_value]
  congr 1
  have h0 := le_max_left (commonCutoff (nseedRegions N₁)) (commonCutoff (nseedRegions pairZero_N₁))
  have h1 := le_max_right (commonCutoff (nseedRegions N₁)) (commonCutoff (nseedRegions pairZero_N₁))
  simp only [p1SyncCutoff] at h0 h1 ⊢
  unfold p1SyncK₁ p1SyncCutoff
  omega

theorem pairOneSync_characteristicMatching (N₁ : P1Seeds τs) :
    (pairOneSync τs N₁).pair.CharacteristicMatching :=
  pairOneAt_characteristicMatching τs _ _

theorem pairOneSync_zeroBaseCharacteristic (N₁ : P1Seeds τs) :
    (pairOneSync τs N₁).pair.ZeroBaseCharacteristic :=
  pairOneAt_zeroBaseCharacteristic τs _ _

theorem pairOneSync_card₁ (N₁ : P1Seeds τs) : Fintype.card (pairOneSync τs N₁).ι₁ = 2 := rfl
theorem pairOneSync_card₀ (N₁ : P1Seeds τs) : Fintype.card (pairOneSync τs N₁).ι₀ = 1 := rfl

/-! ### With unsynchronized parameters -/

/-- **`GeometricPairData 1`** with the torus seed parameters as common parameters (`k₀ = 0`)
and the genus-2 base the first torus fibre `Fiber (torusBase 1) (τ₀)`. -/
def pairOne : ArithCoh.Jorgenson.ForwardJorgensonM0.GeometricPairData 1 where
  X₁ := P1Base (pairZeroTau 0)
  X₀ := FlatTorus
  ι₁ := Unit ⊕ Unit
  ι₀ := Unit
  pair := pairOneAt (pairZeroTau 0) pairZeroTau pairZeroTau_tendsto
  card₁ := rfl
  card₀ := rfl

end ArithCoh.Jorgenson.Degeneration.PairOne
