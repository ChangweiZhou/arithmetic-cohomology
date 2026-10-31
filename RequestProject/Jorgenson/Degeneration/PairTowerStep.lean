module

public import RequestProject.Jorgenson.Degeneration.IteratedPlumbingBase

/-!
# The plumbing tower: levels, the step, iteration, and the pair of a level

A **tower level** `TowerLevel g d` is a compact connected Riemann surface `X` (bundled as a type
with its instances as fields), with a marking rank `ι` (`card ι = g`), marked charts `B`, a
finite holomorphic atlas `S` containing `B` (indices `e₁ e₂`), a background metric `A`, a spin
atlas `Q`, and `d` **reserved** chart pairs `res k : ReservedCharts B S` (each disjoint from `B`)
which are pairwise disjoint (`res_pairwise`) and carry the same metric as `B`
(`res_matched : MatchedMarkedDisks (res k).R B`).

* `TowerLevel.step L τ : TowerLevel (g + 1) (d)` for `L : TowerLevel g (d + 1)`: the plumbing
  fibre `Fiber L.B τ`, with marked charts the reserved pair `res 0` read on the fibre
  (`secondLevelCharts`), Codex's differential atlas, `fibreBaseMetric`, `fibreSpin`, rank
  `ι ⊕ Unit`, and reserved pairs the remaining `res (k+1)` read on the fibre (`liftReserved`).
  All disjointness and matched-disk facts are proved.
* `TowerLevel.iterate j L τ : TowerLevel (g + j) d` for `L : TowerLevel g (d + j)`.
* `TowerLevel.toPair L τs τ hτ : GeometricOneNodePair (L.step τs).X L.X (L.step τs).ι L.ι`: the
  geometric pair whose member 0 is `L` and whose member 1 is the fixed fibre `L.step τs`
  (common parameters `τ → 0`, zero base characteristics, fibre characteristics extended by `0`);
  matched disks by `secondLevel_matchedMarkedDisks_base` and `res_matched 0`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

attribute [local instance] fiberChartedSpace

/-- Pairwise disjointness of the four domains of two marked pairs. -/
def PairDisjoint {X : Type} [TopologicalSpace X] (R R' : BaseCharts X) : Prop :=
  Disjoint R.first.source R'.first.source ∧ Disjoint R.first.source R'.second.source ∧
    Disjoint R.second.source R'.first.source ∧ Disjoint R.second.source R'.second.source

/-- **A level of the plumbing tower**: a compact connected Riemann surface with marked charts,
atlas, metric, spin atlas, marking rank `g`, and `d` pairwise disjoint reserved chart pairs with
the metric of the marked disks. -/
structure TowerLevel (g d : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [cs : ChartedSpace ℂ X]
  [man : IsManifold complexModel ∞ X]
  [compact : CompactSpace X]
  [conn : ConnectedSpace X]
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  card : Fintype.card ι = g
  B : BaseCharts X
  S : FiniteHolAtlas X
  hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X
  e₁ : S.ι
  e₂ : S.ι
  he₁ : S.chart e₁ = B.first
  he₂ : S.chart e₂ = B.second
  A : AtlasMetric (baseMetricChart (X := X))
  Q : SpinAtlas S
  res : Fin d → ReservedCharts B S
  res_pairwise : ∀ k l, k ≠ l → PairDisjoint (res k).R (res l).R
  res_matched : ∀ k, CitedInputs.MatchedMarkedDisks (res k).R ((res k).first_mem hcharts)
    ((res k).second_mem hcharts) A B (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A

attribute [instance] TowerLevel.top TowerLevel.t2 TowerLevel.cs TowerLevel.man
  TowerLevel.compact TowerLevel.conn TowerLevel.fin TowerLevel.dec

namespace TowerLevel

variable {g d : ℕ}

theorem hfirst (L : TowerLevel g d) : L.B.first ∈ complexGroupoid.maximalAtlas L.X :=
  L.he₁ ▸ L.hcharts L.e₁

theorem hsecond (L : TowerLevel g d) : L.B.second ∈ complexGroupoid.maximalAtlas L.X :=
  L.he₂ ▸ L.hcharts L.e₂

end TowerLevel

/-! ### Lifting reserved charts to the fibre -/

section Lift

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
  {B : BaseCharts X} (τ : Parameter) {S : FiniteHolAtlas X}

/-- Disjoint exterior-chart domains stay disjoint on the fibre. -/
theorem lift_source_disjoint {k k' : S.ι}
    (h : Disjoint (S.chart k).source (S.chart k').source) :
    Disjoint (differentialChart B τ S (Sum.inl k)).source
      (differentialChart B τ S (Sum.inl k')).source := by
  rw [differentialChart_inl_source, differentialChart_inl_source,
    Set.disjoint_image_iff (exterior_openEmbedding B τ).injective]
  exact h.preimage _

/-- Pairwise disjointness of two reserved pairs transfers to their second-level charts. -/
theorem secondLevel_pairDisjoint {R R' : ReservedCharts B S} (h : PairDisjoint R.R R'.R) :
    PairDisjoint (secondLevelCharts τ R) (secondLevelCharts τ R') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨lift_source_disjoint τ ?_, lift_source_disjoint τ ?_, lift_source_disjoint τ ?_,
    lift_source_disjoint τ ?_⟩
  · rw [R.hr₁, R'.hr₁]; exact h1
  · rw [R.hr₁, R'.hr₂]; exact h2
  · rw [R.hr₂, R'.hr₁]; exact h3
  · rw [R.hr₂, R'.hr₂]; exact h4

variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

/-- **A reserved pair disjoint from `R₀`, read on the fibre**, is a reserved pair for the
second-level marked charts `secondLevelCharts τ R₀` in Codex's differential atlas. -/
def liftReserved (R₀ R : ReservedCharts B S) (h : PairDisjoint R.R R₀.R) :
    ReservedCharts (secondLevelCharts τ R₀)
      (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) where
  R := secondLevelCharts τ R
  r₁ := Sum.inl R.r₁
  r₂ := Sum.inl R.r₂
  hr₁ := rfl
  hr₂ := rfl
  first_first := (secondLevel_pairDisjoint τ h).1
  first_second := (secondLevel_pairDisjoint τ h).2.1
  second_first := (secondLevel_pairDisjoint τ h).2.2.1
  second_second := (secondLevel_pairDisjoint τ h).2.2.2

theorem liftReserved_R (R₀ R : ReservedCharts B S) (h : PairDisjoint R.R R₀.R) :
    (liftReserved τ hfirst hsecond hcharts R₀ R h).R = secondLevelCharts τ R := rfl

end Lift

/-! ### The step -/

namespace TowerLevel

variable {g d : ℕ}

theorem res_disjoint_zero (L : TowerLevel g (d + 1)) (k : Fin d) :
    PairDisjoint (L.res k.succ).R (L.res 0).R :=
  L.res_pairwise k.succ 0 (Fin.succ_ne_zero k)

/-- The fibre of a level is a complex manifold (Codex's `fiber_isManifold`). -/
theorem fibreManifold (L : TowerLevel g d) (τ : Parameter) :
    IsManifold complexModel ∞ (Fiber L.B τ) :=
  fiber_isManifold L.B τ L.hfirst L.hsecond

/-- The second-level metric on a lifted reserved pair is the metric of the marked disks of `L`;
in particular all lifted pairs and the new marked pair carry the same metric. -/
theorem step_matched (L : TowerLevel g (d + 1)) (τ : Parameter) (k : Fin d) :
    letI := L.fibreManifold τ
    CitedInputs.MatchedMarkedDisks
      (liftReserved τ L.hfirst L.hsecond L.hcharts (L.res 0) (L.res k.succ)
        (L.res_disjoint_zero k)).R
      ((liftReserved τ L.hfirst L.hsecond L.hcharts (L.res 0) (L.res k.succ)
        (L.res_disjoint_zero k)).first_mem
        (plumbingDifferentialAtlas_charts L.B τ L.hfirst L.hsecond L.S L.hcharts))
      ((liftReserved τ L.hfirst L.hsecond L.hcharts (L.res 0) (L.res k.succ)
        (L.res_disjoint_zero k)).second_mem
        (plumbingDifferentialAtlas_charts L.B τ L.hfirst L.hsecond L.S L.hcharts))
      (fibreBaseMetric L.B τ L.hfirst L.hsecond L.A)
      (secondLevelCharts τ (L.res 0))
      (secondLevel_first_mem_maximalAtlas τ L.hfirst L.hsecond L.hcharts (L.res 0))
      (secondLevel_second_mem_maximalAtlas τ L.hfirst L.hsecond L.hcharts (L.res 0))
      (fibreBaseMetric L.B τ L.hfirst L.hsecond L.A) := by
  intro z hz
  have a1 := fibreBaseMetric_secondLevel_first τ L.hfirst L.hsecond L.hcharts L.A
    (L.res k.succ) ((L.res k.succ).R.first_disk hz)
  have a2 := fibreBaseMetric_secondLevel_second τ L.hfirst L.hsecond L.hcharts L.A
    (L.res k.succ) ((L.res k.succ).R.second_disk hz)
  have b1 := fibreBaseMetric_secondLevel_first τ L.hfirst L.hsecond L.hcharts L.A
    (L.res 0) ((L.res 0).R.first_disk hz)
  have b2 := fibreBaseMetric_secondLevel_second τ L.hfirst L.hsecond L.hcharts L.A
    (L.res 0) ((L.res 0).R.second_disk hz)
  have m := L.res_matched k.succ z hz
  have m0 := L.res_matched 0 z hz
  exact ⟨a1.trans (m.1.trans (m0.1.symm.trans b1.symm)),
    a2.trans (m.2.trans (m0.2.symm.trans b2.symm))⟩

/-- **The step of the tower.** The plumbing fibre `Fiber L.B τ` of a level with at least one
reserved pair, with the first reserved pair as new marked pair and the others as reserved
pairs. -/
def step (L : TowerLevel g (d + 1)) (τ : Parameter) : TowerLevel (g + 1) d where
  X := Fiber L.B τ
  cs := fiberChartedSpace L.B τ
  man := L.fibreManifold τ
  ι := L.ι ⊕ Unit
  card := by rw [Fintype.card_sum, L.card, Fintype.card_unit]
  B := secondLevelCharts τ (L.res 0)
  S := plumbingDifferentialAtlas L.B τ L.S L.hcharts L.hfirst L.hsecond
  hcharts := plumbingDifferentialAtlas_charts L.B τ L.hfirst L.hsecond L.S L.hcharts
  e₁ := Sum.inl (L.res 0).r₁
  e₂ := Sum.inl (L.res 0).r₂
  he₁ := rfl
  he₂ := rfl
  A := fibreBaseMetric L.B τ L.hfirst L.hsecond L.A
  Q := fibreSpin τ L.Q L.e₁ L.e₂ L.he₁ L.he₂ L.hcharts
  res k := liftReserved τ L.hfirst L.hsecond L.hcharts (L.res 0) (L.res k.succ)
    (L.res_disjoint_zero k)
  res_pairwise k l hkl := secondLevel_pairDisjoint τ
    (L.res_pairwise k.succ l.succ (fun h => hkl (Fin.succ_injective _ h)))
  res_matched k := L.step_matched τ k

theorem step_X (L : TowerLevel g (d + 1)) (τ : Parameter) : (L.step τ).X = Fiber L.B τ := rfl

theorem step_B (L : TowerLevel g (d + 1)) (τ : Parameter) :
    (L.step τ).B = secondLevelCharts τ (L.res 0) := rfl

theorem step_ι (L : TowerLevel g (d + 1)) (τ : Parameter) : (L.step τ).ι = (L.ι ⊕ Unit) := rfl

/-- Reindexing the number of reserved pairs along an equality. -/
def castD {d' : ℕ} (h : d = d') (L : TowerLevel g d) : TowerLevel g d' := h ▸ L

/-- **Iterating the step** `j` times (every step plumbs at the fixed parameter `τ`). -/
def iterate : (j : ℕ) → {g d : ℕ} → TowerLevel g (d + j) → Parameter → TowerLevel (g + j) d
  | 0, _, _, L, _ => L
  | j + 1, _, d, L, τ => (iterate j (d := d + 1) (L.castD (by omega)) τ).step τ

theorem iterate_zero (L : TowerLevel g d) (τ : Parameter) : iterate 0 L τ = L := rfl

theorem iterate_succ (j : ℕ) (L : TowerLevel g (d + (j + 1))) (τ : Parameter) :
    iterate (j + 1) L τ = (iterate j (d := d + 1) (L.castD (by omega)) τ).step τ := rfl

/-! ### The geometric pair of a level -/

/-- **The geometric pair of a level** `L` (with a reserved pair): member 0 is `L` itself (base
`L.X`, marked charts `L.B`), member 1 is the fixed fibre `L.step τs` (base `Fiber L.B τs`, marked
charts the first reserved pair read on the fibre). Common parameters `τ → 0`; zero base
characteristics, fibre characteristics extended by `0`. -/
def toPair (L : TowerLevel g (d + 1)) (τs : Parameter) (τ : ℕ → Parameter)
    (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0)) :
    GeometricOneNodePair (L.step τs).X L.X (L.step τs).ι L.ι where
  B₁ := (L.step τs).B
  S₁ := (L.step τs).S
  hcharts₁ := (L.step τs).hcharts
  e₁₁ := (L.step τs).e₁
  e₂₁ := (L.step τs).e₂
  he₁₁ := (L.step τs).he₁
  he₂₁ := (L.step τs).he₂
  A₁ := (L.step τs).A
  Q₁ := (L.step τs).Q
  baseα₁ := 0
  baseβ₁ := 0
  fibreα₁ := Sum.elim 0 0
  fibreβ₁ := Sum.elim 0 0
  B₀ := L.B
  S₀ := L.S
  hcharts₀ := L.hcharts
  e₁₀ := L.e₁
  e₂₀ := L.e₂
  he₁₀ := L.he₁
  he₂₀ := L.he₂
  A₀ := L.A
  Q₀ := L.Q
  baseα₀ := 0
  baseβ₀ := 0
  fibreα₀ := Sum.elim 0 0
  fibreβ₀ := Sum.elim 0 0
  τ := τ
  τ_tendsto := hτ
  matched := secondLevel_matchedMarkedDisks_base L.hcharts L.hfirst L.hsecond L.A (L.res 0) τs
    L.B L.hfirst L.hsecond L.A (L.res_matched 0)

variable (L : TowerLevel g (d + 1)) (τs : Parameter) (τ : ℕ → Parameter)
  (hτ : Tendsto (fun n => (τ n).value) atTop (𝓝 0))

theorem toPair_characteristicMatching : (L.toPair τs τ hτ).CharacteristicMatching :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem toPair_zeroBaseCharacteristic : (L.toPair τs τ hτ).ZeroBaseCharacteristic :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Member 1 of the pair of `L` is the level `L.step τs` (all member data). -/
theorem toPair_member₁ :
    (L.toPair τs τ hτ).B₁ = (L.step τs).B ∧ (L.toPair τs τ hτ).S₁ = (L.step τs).S ∧
      (L.toPair τs τ hτ).A₁ = (L.step τs).A ∧ (L.toPair τs τ hτ).Q₁ = (L.step τs).Q :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Member 0 of the pair of `L` is the level `L` (all member data). -/
theorem toPair_member₀ :
    (L.toPair τs τ hτ).B₀ = L.B ∧ (L.toPair τs τ hτ).S₀ = L.S ∧
      (L.toPair τs τ hτ).A₀ = L.A ∧ (L.toPair τs τ hτ).Q₀ = L.Q :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Uniformity of the tower**: member 0 of the pair of the next level `L.step τs` is member 1
of the pair of `L` (same base type, marked charts, atlas, metric and spin atlas). -/
theorem toPair_step_member₀ {d' : ℕ} (L : TowerLevel g (d' + 2)) (τ' : ℕ → Parameter)
    (hτ' : Tendsto (fun n => (τ' n).value) atTop (𝓝 0)) :
    ((L.step τs).toPair τs τ' hτ').B₀ = (L.toPair τs τ hτ).B₁ ∧
      ((L.step τs).toPair τs τ' hτ').S₀ = (L.toPair τs τ hτ).S₁ ∧
      ((L.step τs).toPair τs τ' hτ').A₀ = (L.toPair τs τ hτ).A₁ ∧
      ((L.step τs).toPair τs τ' hτ').Q₀ = (L.toPair τs τ hτ).Q₁ :=
  ⟨rfl, rfl, rfl, rfl⟩

end TowerLevel

end ArithCoh.Jorgenson.Degeneration.PairTower
