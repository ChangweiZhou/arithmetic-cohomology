module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Step
public import RequestProject.Jorgenson.Degeneration.TowerIntersectionSpike1

/-!
# Route D data layer: `TowerFay3` (radial avoidance and smooth exactness (S1))

`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md` (route D, §3 and §7.1) needs two additions to the
tower data `TowerFay2`:

* **radial avoidance** (§7.1, "hypothesis gap"): the loops of the marking `mB` avoid the radial
  segments `R.first.symm [0, 1)`, `R.second.symm [0, 1)` (`pairRadial R`) of the base pair and of
  every reserved pair, and the base arc avoids the radial segments of every reserved pair (the
  reserved arcs avoid the whole marked chart domains of the other pairs already in `ArcPackage`,
  `arcR_radialB`, `arcR_radial`);
* **(S1)**: every closed `C^∞` real form whose periods on the marking loops vanish is exact,
  `SmoothExactRel L.S (markingLoops mB)`; with `genus L.S = g` this gives the Hodge input
  `HodgeDecompositionExistsSmooth L.S` (`TowerFay3.hodge`, by
  `hodgeDecompositionExistsSmooth_of_smoothExactRel`).

Contents:

* `markingLoops m : κ ⊕ κ → ChartLoop S` (A-loops, then B-loops); `radialSeg`, `pairRadial`,
  `pairRadial_subset_pairSources`;
* `RadialAvoid L T` and **`TowerFay3 L`** (`TowerFay2 L` + `radial` + `exact`);
* the step requirements, stated precisely: **`StepExact`** ((S1) on the fibre from (S1) on the
  level — the gluing lemma of §3) and **`StepRadial`** (propagation of the radial avoidance to
  the next level), and **`next3`**: `TowerFay3 L → TowerFay3 (L.step τ)` over `next2`, i.e.
  `(next3 …).toTowerFay2 = next2 …` (`next3_toTowerFay2`).
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

attribute [local instance] fiberChartedSpace

/-! ### Marking loops -/

section Loops

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- **The loops of a symplectic marking**: `inl i ↦ aᵢ`, `inr i ↦ bᵢ`. -/
def markingLoops (m : ArithCoh.Theta.SymplecticMarking S κ) : κ ⊕ κ → ArithCoh.Theta.ChartLoop S :=
  Sum.elim (fun i => (m.a i).toChartLoop) (fun i => (m.b i).toChartLoop)

theorem card_markingLoops : Fintype.card (κ ⊕ κ) = 2 * Fintype.card κ := by
  rw [Fintype.card_sum]; ring

end Loops

/-! ### Radial segments -/

section Radial

variable {X : Type} [TopologicalSpace X]

/-- **The radial segment** `e.symm [0, 1)` of a chart (the positive real radius of the unit
disk). -/
def radialSeg (e : OpenPartialHomeomorph X ℂ) : Set X :=
  (fun x : ℝ => e.symm (x : ℂ)) '' Ico (0 : ℝ) 1

/-- The two radial segments of a marked pair. -/
def pairRadial (R : BaseCharts X) : Set X := radialSeg R.first ∪ radialSeg R.second

theorem radialSeg_subset_source {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : radialSeg e ⊆ e.source := by
  rintro _ ⟨x, hx, rfl⟩
  refine e.map_target (he ?_)
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.1]
  exact hx.2.le

/-- The radial segments lie in the marked chart domains. -/
theorem pairRadial_subset_pairSources (R : BaseCharts X) : pairRadial R ⊆ pairSources R :=
  union_subset_union (radialSeg_subset_source R.first_disk)
    (radialSeg_subset_source R.second_disk)

theorem disjoint_pairRadial_of_pairSources {R : BaseCharts X} {s : Set X}
    (h : Disjoint s (pairSources R)) : Disjoint s (pairRadial R) :=
  h.mono_right (pairRadial_subset_pairSources R)

end Radial

/-! ### The data -/

variable {g d : ℕ}

/-- **Radial avoidance** of the data `T` of a level (`TOWER_INTERSECTION_DESIGN.md` §7.1):

* `loopsB`, `loopsR`: the loops of `T.mB` avoid the radial segments of the base pair and of every
  reserved pair (both charts);
* `arcB`: the base arc avoids the radial segments of every reserved pair. -/
structure RadialAvoid (L : TowerLevel g d) (T : TowerFay2 L) : Prop where
  loopsB : ∀ x, Disjoint (chainImage (markingLoops T.mB x).chain) (pairRadial L.B)
  loopsR : ∀ k x, Disjoint (chainImage (markingLoops T.mB x).chain) (pairRadial (L.res k).R)
  arcB : ∀ k, Disjoint T.arcs.arcB.image (pairRadial (L.res k).R)

/-- The reserved arcs avoid the radial segments of the base pair (from `arcR_avoidB`). -/
theorem arcR_radialB {L : TowerLevel g d} (T : TowerFay2 L) (k : Fin d) :
    Disjoint (T.arcs.arcR k).image (pairRadial L.B) :=
  disjoint_pairRadial_of_pairSources (T.arcs.arcR_avoidB k)

/-- The reserved arcs avoid the radial segments of the other reserved pairs (from `arcR_avoid`). -/
theorem arcR_radial {L : TowerLevel g d} (T : TowerFay2 L) {k l : Fin d} (hkl : k ≠ l) :
    Disjoint (T.arcs.arcR k).image (pairRadial (L.res l).R) :=
  disjoint_pairRadial_of_pairSources (T.arcs.arcR_avoid k l hkl)

/-- **The route-D data of a tower level**: `TowerFay2 L` together with

* `radial`: radial avoidance of the loops of `mB` and of the base arc (`RadialAvoid`);
* `exact`: **(S1)** for `L.S` relative to the loops of `mB`: a closed `C^∞` real form with zero
  periods on all marking loops is exact. -/
structure _root_.ArithCoh.Jorgenson.Degeneration.PairTower.TowerFay3 (L : TowerLevel g d)
    extends TowerFay2 L where
  radial : RadialAvoid L toTowerFay2
  exact : SmoothExactRel L.S (markingLoops toTowerFay2.mB)

/-- **The Hodge input of a `TowerFay3` level** (no elliptic theory: (S1) and the spike). -/
theorem _root_.ArithCoh.Jorgenson.Degeneration.PairTower.TowerFay3.hodge {L : TowerLevel g d}
    (T : TowerFay3 L) (hg : ArithCoh.Theta.genus L.S = g) :
    ArithCoh.Theta.HodgeDecompositionExistsSmooth L.S := by
  haveI := L.compact
  haveI := L.conn
  refine hodgeDecompositionExistsSmooth_of_smoothExactRel (markingLoops T.mB) T.exact ?_
  rw [card_markingLoops, L.card, hg]

/-! ### The step requirements -/

/-- **Step requirement (S1) (the gluing lemma, §3 `smoothExact_fibre`).** For a `TowerFay3`
level, every fibre marking input built on the old loops `T.oldB` whose new B-loop is a neck closure
of the base arc has (S1) on the fibre relative to its marking loops. (The plumbing parameter
always has `‖τ‖ < 1/16`, so the pure neck `4‖τ‖ ≤ |z| ≤ 1/4` and the cut-off band exist for every
`m`.) -/
def StepExact : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g (d + 1)) (T : TowerFay3 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m),
    I.aE = T.oldB.aE → I.bE = T.oldB.bE →
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew →
    SmoothExactRel (stepFib L T.toTowerFay m) (markingLoops I.marking)

/-- **Step requirement (radial avoidance at the next level, §7.1).** For a `TowerFay3` level and
the next-level data `stepOf2 …` built from such an input (old loops `T.oldB`, new B-loop a neck
closure of the base arc) and lifted pairs, the next level satisfies `RadialAvoid`. (Old loops:
lifts of loops avoiding the old radial segments; core: in the neck, disjoint from the lifted
reserved charts; new B-loop: the base arc plus the neck crossing, by `RadialAvoid.arcB`; new base
arc: the lifted reserved arc `arcR 0`, by `arcR_radial`.) -/
def StepRadial : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g (d + 1)) (T : TowerFay3 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (hI : I.char L.Q = 0),
    I.aE = T.oldB.aE → I.bE = T.oldB.bE →
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew →
    ∀ (LP : ∀ k, LiftedPair L T.toTowerFay2 m I k)
      (hprops : NextArcProps L T.toTowerFay2 m I hI LP),
      RadialAvoid (L.step (stepParam L T.toTowerFay m)) (stepOf2 L T.toTowerFay2 m I hI LP hprops)

/-- **The inductive step of the route-D data** `TowerFay3 L → TowerFay3 (L.step τ)` over the
`TowerFay2` step `next2` (same parameter `τ = stepParam … (stepIndex2 …)`), from the step
residuals and the two route-D step requirements. -/
def next3 (hR : StepResiduals) (hE : StepExact) (hRad : StepRadial) (L : TowerLevel g (d + 1))
    (T : TowerFay3 L) :
    TowerFay3 (L.step (stepParam L T.toTowerFay (stepIndex2 hR L T.toTowerFay2))) :=
  let m := stepIndex2 hR L T.toTowerFay2
  let h := stepIndex2_spec hR L T.toTowerFay2
  let bNew := h.choose
  let hb := h.choose_spec.1
  let I := stepInput hR.periods L T.toTowerFay2 m bNew hb h.choose_spec.2.1 h.choose_spec.2.2.1
    h.choose_spec.2.2.2.1
  let hI : I.char L.Q = 0 := stepInput_char hR.periods L T.toTowerFay2 m bNew hb _ _ _
    h.choose_spec.2.2.2.2.1
  let LP : ∀ k, LiftedPair L T.toTowerFay2 m I k := fun k =>
    stepPair hR.periods hR.bilinear hb
      (Classical.choice (hR.restrict L T.toTowerFay2 m I rfl rfl hb k))
      (Classical.choice (h.choose_spec.2.2.2.2.2 k))
  { toTowerFay2 := next2 hR L T.toTowerFay2
    radial := hRad L T m I hI rfl rfl hb LP (hR.arcProps L T.toTowerFay2 m I hI rfl rfl hb LP)
    exact := hE L T m I rfl rfl hb }

theorem next3_toTowerFay2 (hR : StepResiduals) (hE : StepExact) (hRad : StepRadial)
    (L : TowerLevel g (d + 1)) (T : TowerFay3 L) :
    (next3 hR hE hRad L T).toTowerFay2 = next2 hR L T.toTowerFay2 := rfl

/-- A tower level together with its route-D data. -/
structure FayLevel3 (g d : ℕ) where
  L : TowerLevel g d
  T : TowerFay3 L

/-- The next route-D level (plumbing at the synchronized parameter of `next2`). -/
def FayLevel3.next (hR : StepResiduals) (hE : StepExact) (hRad : StepRadial) {g d : ℕ}
    (F : FayLevel3 g (d + 1)) : FayLevel3 (g + 1) d :=
  ⟨F.L.step (stepParam F.L F.T.toTowerFay (stepIndex2 hR F.L F.T.toTowerFay2)),
    next3 hR hE hRad F.L F.T⟩

/-- **The route-D tower** from route-D data at the bottom (`base r`) and the step requirements:
level `j` with `r` reserved pairs left. -/
def syncLevel3 (hR : StepResiduals) (hE : StepExact) (hRad : StepRadial)
    (base : ∀ r, FayLevel3 1 r) : (j r : ℕ) → FayLevel3 (1 + j) r
  | 0, r => base r
  | j + 1, r => (syncLevel3 hR hE hRad base j (r + 1)).next hR hE hRad

end ArithCoh.Jorgenson.Degeneration.TowerFay3
