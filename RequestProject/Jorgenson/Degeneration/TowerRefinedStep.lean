module

public import RequestProject.Jorgenson.Degeneration.TowerChordOpenFinal
public import RequestProject.Jorgenson.Degeneration.FibreSpinNoHarmonicTheta
public import RequestProject.Jorgenson.ThetaC5.Fibre

/-!
# The refined route-D step: the step index chosen where the fibre is good

`TowerFayFinal.next3R` plumbs at `stepIndex3 L T`, an arbitrary index where `StepGood3` holds.
Here the step index is chosen where, in addition, the fibre inherits the two base invariants

* `BaseGood L T`: `θ(0, Ω) ≠ 0` for the period matrix of the marking `T.mB`, and `h⁰ = 0` of the
  spin structure `L.Q`;

and where an arbitrary extra predicate `E.P` holds (`Extra`: any predicate that holds eventually
on good levels; `Extra.none` is `True`). Fibre goodness holds eventually from base goodness:

* the theta-null by the degeneration `θ(0, Ω_m) → θ(0, Ω₀)` of the actual B-period matrices
  (`FibreSpinNoHarmonicTheta.eventually_riemannTheta_ne_zero`, `oneNodePeriods`);
* `h⁰ = 0` by the uniform spin gap of the fibres (`ThetaC5.eventually_fibre_h0_eq_zero`).

The next level's marking is the fibre marking `I.marking` of the step input, whose period matrix
is the actual B-period matrix (`FibreMarkingInput.bPeriodMatrix_eq`), and its spin atlas is the
plumbed spin atlas (`fibreSpin`), so the next level is good again (`nextAt_good`).

* `BaseGood`, `FibreGood`, `eventually_fibreGood`;
* `Extra`, `Extra.none`, `RefinedGood`, `eventually_refinedGood`, `stepIndexR`;
* `nextAt hL L T m h : TowerFay3 (L.step (stepParam L T m))` (the body of `next3R` at an
  arbitrary good index), `nextAt_good`;
* `GoodLevel E g d` (a `FayLevel3` with `BaseGood`), `GoodLevel.next`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerRefined

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.LiftCompletion ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerFay3 ArithCoh.Jorgenson.Degeneration.TowerDual
  ArithCoh.Jorgenson.Degeneration.TowerFayFinal

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-! ### Good bases and good fibres -/

/-- **The base invariants**: the theta-null of the marking `T.mB` and `h⁰ = 0` of `L.Q`. -/
def BaseGood (L : TowerLevel g d) (T : TowerFay L) : Prop :=
  ArithCoh.Theta.riemannTheta (ArithCoh.Theta.periodMatrix L.S T.mB) 0 ≠ 0 ∧
    (spinCocycle L.Q).h0 = 0

/-- **The fibre invariants at index `m`**: the theta-null of the actual B-period matrix of the
`m`-th fibre and `h⁰ = 0` of the plumbed spin structure. -/
def FibreGood (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Prop :=
  ArithCoh.Jorgenson.Theta.riemannTheta
      (T.base.N.bPeriodMatrix T.base.P L.hcharts L.hfirst L.hsecond m) ≠ 0 ∧
    (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁ L.he₂
      L.hcharts)).h0 = 0

/-- **Good bases have good fibres eventually.** -/
theorem eventually_fibreGood (L : TowerLevel g d) (T : TowerFay3 L)
    (hG : BaseGood L T.toTowerFay) : ∀ᶠ m in atTop, FibreGood L T.toTowerFay m := by
  have hm : ArithCoh.Theta.GenusEqMarkingCard L.S T.mB := TowerDualForms.towerFay3_genus L T
  have hθ0 : ArithCoh.Jorgenson.Theta.riemannTheta T.base.P.oldPeriodMatrix ≠ 0 := by
    rw [T.base.hΩ, ← riemannTheta_zero_eq_jorgenson]
    exact hG.1
  have h1 := FibreSpinNoHarmonicTheta.eventually_riemannTheta_ne_zero
    (T.base.N.oneNodePeriods T.base.P L.hcharts L.hfirst L.hsecond)
    (hpos_of_genusEqMarkingCard L.S T.mB hm T.base.hΩ) hθ0
  have h2 := ThetaC5.eventually_fibre_h0_eq_zero L.B L.S L.hcharts L.A L.Q L.e₁ L.e₂ L.he₁ L.he₂
    ((baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr hG.2) (fun m => T.base.N.parameter m)
    (sequenceParameter_tendsto T.base.N.fixed)
  exact h1.and h2

/-! ### The extra eventual predicate -/

/-- **An extra requirement on the step index**: any predicate that holds eventually on the
`TowerFay3` levels with good base. -/
structure Extra where
  P : ∀ {g d : ℕ} (L : TowerLevel g (d + 1)), TowerFay3 L → ℕ → Prop
  ev : ∀ {g d : ℕ} (L : TowerLevel g (d + 1)) (T : TowerFay3 L), BaseGood L T.toTowerFay →
    ∀ᶠ m in atTop, P L T m

/-- No extra requirement. -/
def Extra.none : Extra where
  P _ _ _ := True
  ev _ _ _ := Eventually.of_forall fun _ => trivial

/-- **The refined step condition**: `StepGood3`, a good fibre, and the extra predicate. -/
def RefinedGood (E : Extra) (L : TowerLevel g (d + 1)) (T : TowerFay3 L) (m : ℕ) : Prop :=
  StepGood3 L T.toTowerFay2 m ∧ FibreGood L T.toTowerFay m ∧ E.P L T m

theorem eventually_refinedGood (E : Extra) (L : TowerLevel g (d + 1)) (T : TowerFay3 L)
    (hG : BaseGood L T.toTowerFay) : ∀ᶠ m in atTop, RefinedGood E L T m :=
  (eventually_step3 L T).and ((eventually_fibreGood L T hG).and (E.ev L T hG))

/-- **The refined step index.** -/
def stepIndexR (E : Extra) (L : TowerLevel g (d + 1)) (T : TowerFay3 L)
    (hG : BaseGood L T.toTowerFay) : ℕ :=
  (eventually_refinedGood E L T hG).exists.choose

theorem stepIndexR_spec (E : Extra) (L : TowerLevel g (d + 1)) (T : TowerFay3 L)
    (hG : BaseGood L T.toTowerFay) : RefinedGood E L T (stepIndexR E L T hG) :=
  (eventually_refinedGood E L T hG).exists.choose_spec

/-! ### The step at an arbitrary good index -/

/-- The step input at a `StepGood3` index (as in `next3R`). -/
abbrev inputAt (L : TowerLevel g (d + 1)) (T : TowerFay3 L) (m : ℕ)
    (h : StepGood3 L T.toTowerFay2 m) :
    FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m :=
  stepInput3 closurePeriods L T.toTowerFay2 m h.choose h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2.1 h.choose_spec.2.2.2.1

/-- **The route-D step at an arbitrary `StepGood3` index** (the body of `next3R`). -/
def nextAt (hL : LiftBilinearMarkedR) (L : TowerLevel g (d + 1)) (T : TowerFay3 L) (m : ℕ)
    (h : StepGood3 L T.toTowerFay2 m) : TowerFay3 (L.step (stepParam L T.toTowerFay m)) :=
  let bNew := h.choose
  let hb := h.choose_spec.1
  let I := inputAt L T m h
  let hI : I.char L.Q = 0 := stepInput3_char L T.toTowerFay2 m bNew hb _ _ _
    h.choose_spec.2.2.2.2.1
  let hH : ArithCoh.Theta.HodgeDecompositionExistsSmooth (stepFib L T.toTowerFay m) :=
    fibre_hodge L T.toTowerFay2 m bNew (stepExactLoops L T m bNew hb)
  let LP : ∀ k, LiftedPair L T.toTowerFay2 m I k := fun k =>
    stepPairR hL hb (marking_avoid_lifted L T m I rfl rfl hb k) hH
      (Classical.choice (stepRestrict L T.toTowerFay2 m I rfl rfl hb k))
      (Classical.choice (h.choose_spec.2.2.2.2.2 k))
  let hprops := stepArcProps L T.toTowerFay2 m I hI rfl rfl hb LP
  { toTowerFay2 := stepOf2 L T.toTowerFay2 m I hI LP hprops
    radial := stepRadial L T m I hI rfl rfl hb LP hprops
    exact := stepExact L T m I rfl rfl hb }

theorem nextAt_mB (hL : LiftBilinearMarkedR) (L : TowerLevel g (d + 1)) (T : TowerFay3 L)
    (m : ℕ) (h : StepGood3 L T.toTowerFay2 m) :
    (nextAt hL L T m h).mB = (inputAt L T m h).marking := rfl

/-- **The next level is good at a good fibre.** -/
theorem nextAt_good (hL : LiftBilinearMarkedR) (L : TowerLevel g (d + 1)) (T : TowerFay3 L)
    (m : ℕ) (h : StepGood3 L T.toTowerFay2 m) (hF : FibreGood L T.toTowerFay m) :
    BaseGood (L.step (stepParam L T.toTowerFay m)) (nextAt hL L T m h).toTowerFay := by
  refine ⟨?_, hF.2⟩
  change ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix _ (inputAt L T m h).marking) 0 ≠ 0
  rw [← (inputAt L T m h).bPeriodMatrix_eq, riemannTheta_zero_eq_jorgenson]
  exact hF.1

/-! ### Good levels -/

/-- **A good route-D level**: a `FayLevel3` with good base. -/
structure GoodLevel (g d : ℕ) where
  F : FayLevel3 g d
  good : BaseGood F.L F.T.toTowerFay

namespace GoodLevel

variable (E : Extra)

/-- The refined step index of a good level. -/
def index (G : GoodLevel g (d + 1)) : ℕ := stepIndexR E G.F.L G.F.T G.good

theorem index_spec (G : GoodLevel g (d + 1)) : RefinedGood E G.F.L G.F.T (G.index E) :=
  stepIndexR_spec E G.F.L G.F.T G.good

/-- The refined plumbing parameter of a good level. -/
def param (G : GoodLevel g (d + 1)) : Parameter :=
  stepParam G.F.L G.F.T.toTowerFay (G.index E)

/-- **The next good level** (plumbing at the refined parameter). -/
def next (G : GoodLevel g (d + 1)) : GoodLevel (g + 1) d where
  F := ⟨G.F.L.step (G.param E),
    nextAt liftBilinearMarkedR_proved G.F.L G.F.T (G.index E) (G.index_spec E).1⟩
  good := nextAt_good liftBilinearMarkedR_proved G.F.L G.F.T (G.index E) (G.index_spec E).1
    (G.index_spec E).2.1

theorem next_L (G : GoodLevel g (d + 1)) : (G.next E).F.L = G.F.L.step (G.param E) := rfl

/-- The extra predicate holds at the refined index. -/
theorem extra (G : GoodLevel g (d + 1)) : E.P G.F.L G.F.T (G.index E) := (G.index_spec E).2.2

end GoodLevel

end ArithCoh.Jorgenson.Degeneration.TowerRefined
