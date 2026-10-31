module

public import RequestProject.Jorgenson.Degeneration.MarkingLiftAlgebra
public import RequestProject.Jorgenson.Degeneration.TowerFayStep

/-!
# Reducing the residual `MarkingLift` (eventual fibre markings of a tower level)

`MarkingLift` asks, for every tower level `L` with Fay data `T`, eventually in `m`, for a
`FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m` with `I.char L.Q = 0`.

## A necessary compatibility (not contained in `TowerFay`)

A `FibreMarkingInput` requires exterior **embedded** loops `aE a`, `bE i` whose chains are
*literally* Codex's old chains `N.oldA a`, `P.oldB i` (`fay_a`, `fay_b`) and which forget to the
base marking loops `m.a a`, `m.b i` (`base_a`, `base_b`). These four fields do not depend on the
index `m`; they form `OldLoops N D m`. Hence (`compatible_of_eventualFibreMarkings`)

  `EventualFibreMarkings L T → T.Compatible`,  `T.Compatible := Nonempty (OldLoops …)`,

and `MarkingLift → ∀ L T, T.Compatible` (`compatible_of_markingLift`). The fields of `TowerFay`
relate `T.mB` and `T.base.N`, `T.base.P` only through the period matrix (`T.base.hΩ`), so this
compatibility is an *additional* requirement on the Fay data of a level (in particular on the
output `Sd 0` of `SeedLift` used in `TowerFay.stepOf`: its old chains must be the chains of the
loops of `I.marking`, read in the exterior of the new marked pair). In particular, `MarkingLift`
cannot be derived from the existing residuals without it. (No `ChainDeformation` freedom exists
for the old loops: their chains are forced by `fay_a`, `fay_b`.)

## The reduction (proved)

Given old loops `O : OldLoops N D m` and an embedded new B-loop `bNew` with Codex's crossing
periods (`CrossingPeriods`), the three analytic conditions of `FibreMarkingInput` reduce to
statements on Codex's normalized forms and period matrix `fayΩ n = N.bPeriodMatrix …` of the
`n`-th fibre, **independent of the loops** (via `MarkingLiftAlgebra` and `geometric_expansion`
with the fixed first-kind basis `F`):

* (α′) `PeriodSymm n`: `fayΩ n i j = fayΩ n j i`;
* (β′) `AreaBasis n`: `⟨w j, w k⟩ = (i/2)(conj (fayΩ n j k) − fayΩ n k j)` for every chart
  partition (`w j` the junk-free Codex form);
* (γ′) `LatticePeriods n`: for every closed chart loop `γ`, `∫_γ w j = p j + ∑ᵢ q i fayΩ n i j`
  with `p q : ι ⊕ Unit → ℤ`.

`mkInput` builds the `FibreMarkingInput`. For the characteristic, the old part is the base
characteristic (`0` for a level) and the core is NS, so `char_eq_zero_iff`:
`I.char Q = 0 ↔ q(I.bNew) = 0`.

**Main statements.** `eventualFibreMarkings_of`: for a level, `T.Compatible`, eventual (α′),
(β′), (γ′) and eventual new B-loops `NewBLoop L T m` (crossing periods and `q = 0`) give
`EventualFibreMarkings L T`; `markingLift_of_residuals : MarkingLiftResiduals → MarkingLift`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.MarkingLift

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
variable (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **The old loops of a fibre marking** (the index-independent part of `FibreMarkingInput`):
exterior embedded loops with chains literally Codex's old chains, forgetting to the base marking. -/
structure OldLoops where
  aE : ι → ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)
  bE : ι → ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)
  base_a : ∀ i, m.a i = toBaseLoop S B.exterior B.exterior_nonempty (aE i)
  base_b : ∀ i, m.b i = toBaseLoop S B.exterior B.exterior_nonempty (bE i)
  fay_a : ∀ a, ∃ h : (aE a).len = N.oldSegments a, h ▸ (aE a).chain = N.oldA a
  fay_b : ∀ i, ∃ h : (bE i).len = D.oldSegments i, h ▸ (bE i).chain = D.oldB i

variable {hcharts he₁ he₂ N D m} in
/-- Every fibre-marking input contains old loops. -/
def _root_.ArithCoh.Jorgenson.Degeneration.FibreMarking.FibreMarkingInput.oldLoops {n : ℕ}
    (I : FibreMarkingInput hcharts he₁ he₂ N D m n) : OldLoops N D m where
  aE := I.aE
  bE := I.bE
  base_a := I.base_a
  base_b := I.base_b
  fay_a := I.fay_a
  fay_b := I.fay_b

/-- The `n`-th fibre atlas. -/
abbrev fibAt (n : ℕ) : FiniteHolAtlas (Fiber B (N.parameter n)) :=
  plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)

/-- Codex's normalized forms on the `n`-th fibre. -/
abbrev fayForm (n : ℕ) (j : ι ⊕ Unit) : Differential (fibAt hcharts he₁ he₂ N n) ℂ :=
  N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j

/-- The same forms as (junk-free) holomorphic forms. -/
abbrev fayW (n : ℕ) (j : ι ⊕ Unit) : ArithCoh.Theta.holForms (fibAt hcharts he₁ he₂ N n) :=
  ArithCoh.Theta.differentialToHolForm _ (fayForm hcharts he₁ he₂ N n j)

/-- Codex's A-period functionals on the `n`-th fibre. -/
abbrev fayA (n : ℕ) (j : ι ⊕ Unit) :
    ArithCoh.Theta.holForms (fibAt hcharts he₁ he₂ N n) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chartChainIntegral _ (N.aCycles hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j)

/-- Codex's B-period matrix of the `n`-th fibre (row: B-cycle, column: form). -/
abbrev fayΩ (n : ℕ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n

/-- (α′) **Symmetry of Codex's B-period matrix** of the `n`-th fibre. -/
def PeriodSymm (n : ℕ) : Prop :=
  ∀ i j, fayΩ hcharts he₁ he₂ N D n i j = fayΩ hcharts he₁ he₂ N D n j i

/-- (β′) **The area identity on Codex's basis** of the `n`-th fibre. -/
def AreaBasis (n : ℕ) : Prop :=
  ∀ (Pt : ArithCoh.Theta.ChartPartition (fibAt hcharts he₁ he₂ N n)) (j k : ι ⊕ Unit),
    ArithCoh.Theta.formInner _ Pt (fayW hcharts he₁ he₂ N n j) (fayW hcharts he₁ he₂ N n k) =
      (Complex.I / 2) * (conj (fayΩ hcharts he₁ he₂ N D n j k) - fayΩ hcharts he₁ he₂ N D n k j)

/-- (γ′) **Fay periods of closed chart loops are lattice vectors** `ℤ^{g+1} + ℤ^{g+1} Ω`. -/
def LatticePeriods (n : ℕ) : Prop :=
  ∀ γ : ArithCoh.Theta.ChartLoop (fibAt hcharts he₁ he₂ N n), ∃ p q : ι ⊕ Unit → ℤ, ∀ j,
    γ.chain.integral (fayForm hcharts he₁ he₂ N n j) =
      (p j : ℂ) + ∑ i, (q i : ℂ) * fayΩ hcharts he₁ he₂ N D n i j

/-- The crossing-period condition on a new B-loop. -/
def CrossingPeriods (n : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (fibAt hcharts he₁ he₂ N n)) : Prop :=
  ∀ j, bNew.chain.integral (fayForm hcharts he₁ he₂ N n j) =
    (N.bCycles D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n (Sum.inr ())).integral
      (fayForm hcharts he₁ he₂ N n j)

theorem coe_sum_apply {M' : Type} [TopologicalSpace M'] {S' : FiniteHolAtlas M'}
    {κ : Type} (s : Finset κ) (c : κ → ℂ) (w : κ → ArithCoh.Theta.holForms S') (i : S'.ι) (z : ℂ) :
    (∑ j ∈ s, c j • w j).1 i z = ∑ j ∈ s, c j * (w j).1 i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    rfl

theorem coefficient_sum_apply {M' : Type} [TopologicalSpace M'] {S' : FiniteHolAtlas M'}
    {κ : Type} (s : Finset κ) (c : κ → ℂ) (w : κ → Differential S' ℂ) (i : S'.ι) (z : ℂ) :
    coefficient (∑ j ∈ s, c j • w j) i z = ∑ j ∈ s, c j * coefficient (w j) i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    rfl

/-- **Codex's forms span the holomorphic forms of every fibre** (`geometric_expansion` with the
fixed normalized first-kind basis `F`). -/
theorem fay_spans (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA) (n : ℕ) :
    Spans (fibAt hcharts he₁ he₂ N n) (fayA hcharts he₁ he₂ N n) (fayW hcharts he₁ he₂ N n) := by
  intro f
  have h := N.geometric_expansion F hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n
    (ArithCoh.Theta.holFormToDifferential _ f)
  simp only [NormalizedSeedCollection.geometricForm, ← map_smul, ← map_sum] at h
  have hc := (classOf_eq_iff _ _).mp h
  apply Subtype.ext
  funext i z
  change f.1 i z = (∑ j, fayA hcharts he₁ he₂ N n j f • fayW hcharts he₁ he₂ N n j).1 i z
  rw [coe_sum_apply]
  by_cases hz : z ∈ ((fibAt hcharts he₁ he₂ N n).chart i).target
  · have h1 := hc i z hz
    rw [coefficient_sum_apply] at h1
    simp only [ArithCoh.Theta.differentialToHolForm_apply_of_mem _ _ hz]
    exact h1
  · rw [ArithCoh.Theta.holForms_eq_zero_off_target _ _ _ hz]
    simp only [ArithCoh.Theta.holForms_eq_zero_off_target _ _ _ hz, mul_zero,
      Finset.sum_const_zero]

variable {hcharts he₁ he₂ N D m}

/-- The A-loops of the marking have Codex's A-periods on Codex's basis. -/
theorem alpha_w (O : OldLoops N D m) (n : ℕ) (a j : ι ⊕ Unit) :
    ArithCoh.Theta.chainIntegral _
        (fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) O.aE a).toChartLoop
        (fayW hcharts he₁ he₂ N n j) = if a = j then 1 else 0 := by
  rw [ArithCoh.Theta.chainIntegral_differentialToHolForm]
  rw [← N.a_periods hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n a j]
  cases a with
  | inl a =>
    obtain ⟨h, hc⟩ := O.fay_a a
    exact exteriorChartChain_integral_cast B (N.parameter n) S hcharts _ _ h _ _ hc _
  | inr u => cases u; rfl

/-- The B-loops of the marking have Codex's B-periods on Codex's basis. -/
theorem beta_w (O : OldLoops N D m) (n : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (fibAt hcharts he₁ he₂ N n))
    (hcross : CrossingPeriods hcharts he₁ he₂ N D n bNew) (i j : ι ⊕ Unit) :
    ArithCoh.Theta.chainIntegral _
        (fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) O.bE bNew
          i).toChartLoop (fayW hcharts he₁ he₂ N n j) = fayΩ hcharts he₁ he₂ N D n i j := by
  rw [ArithCoh.Theta.chainIntegral_differentialToHolForm]
  cases i with
  | inl i =>
    obtain ⟨h, hc⟩ := O.fay_b i
    exact exteriorChartChain_integral_cast B (N.parameter n) S hcharts _ _ h _ _ hc _
  | inr u => cases u; exact hcross j

/-- **A fibre-marking input from old loops, a new B-loop with the crossing periods, and the three
loop-independent conditions (α′), (β′), (γ′).** -/
def mkInput (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (O : OldLoops N D m) (n : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (fibAt hcharts he₁ he₂ N n))
    (hcross : CrossingPeriods hcharts he₁ he₂ N D n bNew)
    (hsymm : PeriodSymm hcharts he₁ he₂ N D n) (harea : AreaBasis hcharts he₁ he₂ N D n)
    (hlat : LatticePeriods hcharts he₁ he₂ N D n) :
    FibreMarkingInput hcharts he₁ he₂ N D m n where
  aE := O.aE
  bE := O.bE
  bNew := bNew
  base_a := O.base_a
  base_b := O.base_b
  fay_a := O.fay_a
  fay_b := O.fay_b
  crossing_periods := hcross
  holo_alt f g :=
    holoAlt_of_symm (fay_spans hcharts he₁ he₂ N F n) (alpha_w O n) (beta_w O n bNew hcross)
      hsymm f g
  inner_eq Pt f g :=
    innerEq_of_area (fay_spans hcharts he₁ he₂ N F n) (alpha_w O n) (beta_w O n bNew hcross)
      harea Pt f g
  generates γ := by
    obtain ⟨p, q, h⟩ := hlat γ
    refine ⟨p, q, fun f => ?_⟩
    refine generates_of_lattice (fay_spans hcharts he₁ he₂ N F n) (alpha_w O n)
      (beta_w O n bNew hcross) _ p q (fun j => ?_) f
    rw [ArithCoh.Theta.chainIntegral_differentialToHolForm]
    exact h j

@[simp] theorem mkInput_bNew (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (O : OldLoops N D m) (n : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (fibAt hcharts he₁ he₂ N n))
    (hcross hsymm harea hlat) :
    (mkInput F O n bNew hcross hsymm harea hlat).bNew = bNew := rfl

/-- **The plumbed characteristic vanishes iff `q(bNew) = 0`** (for a base marking of
characteristic `0`): the old part is the base characteristic, the core is NS. -/
theorem char_eq_zero_iff [PreconnectedSpace X] {n : ℕ}
    (I : FibreMarkingInput hcharts he₁ he₂ N D m n) (Q : SpinAtlas S)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) 0) :
    I.char Q = 0 ↔ ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      I.bNew.toImmersedLoop = 0 := by
  have hold := I.restrictChar_char Q 0 hε
  have hnode := I.char_node Q
  constructor
  · intro h
    exact congrArg (fun c : ArithCoh.Theta.HalfChar (ι ⊕ Unit) => c.2 (Sum.inr ())) h
  · intro hq
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · rcases j with a | u
      · exact congrFun (congrArg Prod.fst hold) a
      · cases u; exact hnode
    · rcases j with a | u
      · exact congrFun (congrArg Prod.snd hold) a
      · cases u; exact hq

/-! ### Conversely: every input satisfies (α′), (β′), (γ′) -/

theorem periodSymm_of_input {n : ℕ} (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    PeriodSymm hcharts he₁ he₂ N D n :=
  symm_of_holoAlt (alpha_w I.oldLoops n) (beta_w I.oldLoops n I.bNew I.crossing_periods)
    I.holo_alt

theorem areaBasis_of_input {n : ℕ} (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    AreaBasis hcharts he₁ he₂ N D n :=
  area_of_innerEq (alpha_w I.oldLoops n) (beta_w I.oldLoops n I.bNew I.crossing_periods)
    I.inner_eq

theorem latticePeriods_of_input {n : ℕ} (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    LatticePeriods hcharts he₁ he₂ N D n := by
  intro γ
  obtain ⟨p, q, h⟩ := I.generates γ
  refine ⟨p, q, fun j => ?_⟩
  rw [← ArithCoh.Theta.chainIntegral_differentialToHolForm]
  exact lattice_of_generates (alpha_w I.oldLoops n)
    (beta_w I.oldLoops n I.bNew I.crossing_periods) _ p q h j

end Fibre

/-! ### Tower levels -/

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- The old loops of a level with Fay data (w.r.t. its base seed data). -/
abbrev TowerOldLoops (L : TowerLevel g d) (T : TowerFay L) : Type :=
  OldLoops T.base.N T.base.P T.mB

/-- **Compatibility of the Fay data of a level**: the base marking `T.mB` consists of exterior
embedded loops whose chains are Codex's old chains `T.base.N.oldA`, `T.base.P.oldB`. -/
def _root_.ArithCoh.Jorgenson.Degeneration.PairTower.TowerFay.Compatible {L : TowerLevel g d}
    (T : TowerFay L) : Prop :=
  Nonempty (TowerOldLoops L T)

/-- **Compatibility is necessary** for eventual fibre markings. -/
theorem compatible_of_eventualFibreMarkings (L : TowerLevel g d) (T : TowerFay L)
    (h : EventualFibreMarkings L T) : T.Compatible := by
  obtain ⟨m, I, -⟩ := h.exists
  exact ⟨I.oldLoops⟩

/-- **`MarkingLift` forces every level's Fay data to be compatible.** -/
theorem compatible_of_markingLift (h : MarkingLift) (L : TowerLevel g d) (T : TowerFay L) :
    T.Compatible :=
  compatible_of_eventualFibreMarkings L T (h L T)

/-- (α′) on the `m`-th fibre of a level. -/
abbrev LevelPeriodSymm (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Prop :=
  PeriodSymm L.hcharts L.he₁ L.he₂ T.base.N T.base.P m

/-- (β′) on the `m`-th fibre of a level. -/
abbrev LevelAreaBasis (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Prop :=
  AreaBasis L.hcharts L.he₁ L.he₂ T.base.N T.base.P m

/-- (γ′) on the `m`-th fibre of a level. -/
abbrev LevelLatticePeriods (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Prop :=
  LatticePeriods L.hcharts L.he₁ L.he₂ T.base.N T.base.P m

/-- **A new B-loop on the `m`-th fibre of a level**: an embedded loop with Codex's crossing
periods and spin value `q = 0` for Codex's plumbed spin structure of `L.Q`. -/
def NewBLoop (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Prop :=
  ∃ bNew : ArithCoh.Theta.EmbeddedLoop (fibAt L.hcharts L.he₁ L.he₂ T.base.N m),
    CrossingPeriods L.hcharts L.he₁ L.he₂ T.base.N T.base.P m bNew ∧
    ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁ L.he₂
        L.hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂
        L.he₁ L.he₂ L.hcharts))
      bNew.toImmersedLoop = 0

/-- **Eventual fibre markings of a level from the reduced conditions.** -/
theorem eventualFibreMarkings_of (L : TowerLevel g d) (T : TowerFay L) (hc : T.Compatible)
    (hα : ∀ᶠ m in atTop, LevelPeriodSymm L T m) (hβ : ∀ᶠ m in atTop, LevelAreaBasis L T m)
    (hγ : ∀ᶠ m in atTop, LevelLatticePeriods L T m) (hb : ∀ᶠ m in atTop, NewBLoop L T m) :
    EventualFibreMarkings L T := by
  obtain ⟨O⟩ := hc
  filter_upwards [hα, hβ, hγ, hb] with m h1 h2 h3 ⟨bNew, hcross, hq⟩
  refine ⟨mkInput T.base.F O m bNew hcross h1 h2 h3, ?_⟩
  exact (char_eq_zero_iff _ L.Q T.hε).mpr hq

/-- Conversely, eventual fibre markings give eventual new B-loops. -/
theorem eventually_newBLoop (L : TowerLevel g d) (T : TowerFay L)
    (h : EventualFibreMarkings L T) : ∀ᶠ m in atTop, NewBLoop L T m := by
  filter_upwards [h] with m ⟨I, hI⟩
  exact ⟨I.bNew, I.crossing_periods, (char_eq_zero_iff I L.Q T.hε).mp hI⟩

/-- **The reduced residuals of `MarkingLift`**: for every level with Fay data, compatibility of
the Fay data, eventually (α′), (β′), (γ′) on Codex's fibre forms, and eventual new B-loops. -/
def MarkingLiftResiduals : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L),
    T.Compatible ∧ (∀ᶠ m in atTop, LevelPeriodSymm L T m) ∧
      (∀ᶠ m in atTop, LevelAreaBasis L T m) ∧ (∀ᶠ m in atTop, LevelLatticePeriods L T m) ∧
      (∀ᶠ m in atTop, NewBLoop L T m)

/-- **`MarkingLift` from the reduced residuals.** -/
theorem markingLift_of_residuals (h : MarkingLiftResiduals) : MarkingLift := by
  intro g d L T
  obtain ⟨hc, hα, hβ, hγ, hb⟩ := h L T
  exact eventualFibreMarkings_of L T hc hα hβ hγ hb

/-- **The reduction is exact**: eventual fibre markings of a level are equivalent to
compatibility, eventual (α′), (β′), (γ′), and eventual new B-loops. -/
theorem eventualFibreMarkings_iff (L : TowerLevel g d) (T : TowerFay L) :
    EventualFibreMarkings L T ↔
      T.Compatible ∧ (∀ᶠ m in atTop, LevelPeriodSymm L T m) ∧
        (∀ᶠ m in atTop, LevelAreaBasis L T m) ∧ (∀ᶠ m in atTop, LevelLatticePeriods L T m) ∧
        (∀ᶠ m in atTop, NewBLoop L T m) := by
  constructor
  · intro h
    refine ⟨compatible_of_eventualFibreMarkings L T h, ?_, ?_, ?_, eventually_newBLoop L T h⟩
    · filter_upwards [h] with m ⟨I, _⟩
      exact periodSymm_of_input I
    · filter_upwards [h] with m ⟨I, _⟩
      exact areaBasis_of_input I
    · filter_upwards [h] with m ⟨I, _⟩
      exact latticePeriods_of_input I
  · rintro ⟨hc, hα, hβ, hγ, hb⟩
    exact eventualFibreMarkings_of L T hc hα hβ hγ hb

/-- **`MarkingLift` is equivalent to its reduced residuals.** -/
theorem markingLift_iff_residuals : MarkingLift ↔ MarkingLiftResiduals :=
  ⟨fun h _ _ L T => (eventualFibreMarkings_iff L T).mp (h L T), markingLift_of_residuals⟩

end ArithCoh.Jorgenson.Degeneration.MarkingLift
