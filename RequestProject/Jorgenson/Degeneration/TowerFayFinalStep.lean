module

public import RequestProject.Jorgenson.Degeneration.TowerDualOldResidual
public import RequestProject.Jorgenson.Degeneration.TowerFay3Exact
public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomSpin

/-!
# Route D, final: the tower step from `LevelAnalytic3` and the radial form of `LiftBilinearMarked`

## The radial-avoiding coupling residual `LiftBilinearMarkedR`

`TowerFay2Step.LiftBilinearMarked` quantifies over **every** symplectic marking `mF` of the fibre
whose loops are exterior loops of the lifted pair. As `TOWER_INTERSECTION_DESIGN.md` §0/§7.1
("hypothesis gap") and §5 note, this is stronger than Riemann's relation: a B-loop of `mF` may make
a keyhole detour around the pole `q₁` inside the annulus `1/4 < |z| < r` (still an exterior loop,
still disjoint from a crossing arc starting on `|z| = r`, same holomorphic periods), which shifts
`∫_{B} ω₃` by `±1` and leaves the right-hand side unchanged. Every such detour meets the radial
segment `R.first.symm [0, 1)`. Hence the residual actually needed (and the one route D §5 proves)
adds the hypotheses

* `hrad`: the loops of `mF` avoid the radial segments of the lifted pair (`pairRadial`);
* `hH`: the Hodge input on the fibre (`HodgeDecompositionExistsSmooth`).

`liftBilinearMarkedR_of` : `LiftBilinearMarked → LiftBilinearMarkedR` (it only adds hypotheses).

## The step of route-D data from `LevelAnalytic3` and `LiftBilinearMarkedR`

In the tower, the marking `I.marking` built on the old loops and a neck closure satisfies both
extra hypotheses: `marking_avoid_lifted` (radial avoidance of the `TowerFay3` level) and
`fibre_hodge` + `stepExactLoops`. So, with every other step residual proved (`neckClosing`,
`closurePeriods`, `stepRestrict`, `stepArcProps`, `stepExact`, `stepRadial`) and the analytic
residual replaced by the proved `levelAnalytic3_proved` (lattice periods `LevelLatticePeriods`,
consumed by `stepInput3`):

* `StepGood3`, `eventually_step3`, `stepIndex3`;
* `stepPairR` (as `TowerFay2.stepPair`, the coupling from `LiftBilinearMarkedR`);
* **`next3R hL : TowerFay3 L → TowerFay3 (L.step τ)`**.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFayFinal

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.LiftCompletion ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerFay3 ArithCoh.Jorgenson.Degeneration.TowerDual

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-! ### The coupling residual with radial avoidance and the Hodge input -/

/-- **Residual (third-kind bilinear coupling for the marking's own B-loops, radial form).** As
`LiftBilinearMarked`, for markings `mF` whose loops avoid the radial segments of the lifted pair
(`hrad`) on a fibre with the Hodge input (`hH`) — the statement of
`TOWER_INTERSECTION_DESIGN.md` §5 ("Needed hypothesis"). -/
def LiftBilinearMarkedR : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)
    (mF : ArithCoh.Theta.SymplecticMarking (stepFib L T m) (L.ι ⊕ Unit)),
    (∀ x, Disjoint (chainImage (markingLoops mF x).chain)
      (pairRadial (secondLevelCharts (stepParam L T m) R))) →
    ArithCoh.Theta.HodgeDecompositionExistsSmooth (stepFib L T m) →
    ∀ (N : NormalizedSeedCollection (ι := L.ι ⊕ Unit) (secondLevelCharts (stepParam L T m) R)
      (stepFib L T m) (Sum.inl R.r₁) (Sum.inl R.r₂)),
    (∀ a, (N.data (Sum.inl a)).seed =
      restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) →
    (∀ a, ∃ γ : ArithCoh.Theta.EmbeddedLoop (openAtlas (stepFib L T m)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty),
      mF.a a = toBaseLoop _ _ _ γ ∧ ∃ h : γ.len = N.oldSegments a, h ▸ γ.chain = N.oldA a) →
    ∀ (bE : L.ι ⊕ Unit → ArithCoh.Theta.EmbeddedLoop (openAtlas (stepFib L T m)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty)),
      (∀ i, mF.b i = toBaseLoop _ _ _ (bE i)) →
      (∀ i (ω : Differential (stepFib L T m) ℂ),
        (bE i).chain.integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
          (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
          (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i).integral ω) →
    ∀ (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
      (c : CrossingArc (secondLevelCharts (stepParam L T m) R) (stepFib L T m) r hr hr1),
      (∀ i, Disjoint (chainImage (toBaseChain _ _ _ c.chain)) (loopImage (mF.a i)) ∧
        Disjoint (chainImage (toBaseChain _ _ _ c.chain)) (loopImage (mF.b i))) →
      ∀ i, (bE i).chain.integral (N.data (Sum.inr ())).seed =
        c.chain.integral (N.data (Sum.inl i)).seed +
          regularCrossingLimit (N.fixed (Sum.inl i)).seedCoefficients r

/-- The unrestricted residual implies the radial form (it only adds hypotheses). -/
theorem liftBilinearMarkedR_of (h : LiftBilinearMarked) : LiftBilinearMarkedR := by
  intro g d L T m R mF _ _ N hN hA bE hb hbT r hr hr1 c hc
  exact h L T m R mF N hN hA bE hb hbT r hr hr1 c hc

/-! ### One lifted pair from the radial coupling -/

/-- **One lifted pair** (as `TowerFay2.stepPair`), the coupling from `LiftBilinearMarkedR`, with
the radial avoidance `hrad` of the marking and the Hodge input `hH` of the fibre. -/
def stepPairR (hL : LiftBilinearMarkedR) {L : TowerLevel g d}
    {T : TowerFay2 L} {m : ℕ}
    {I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m} {k : Fin d}
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew)
    (hrad : ∀ x, Disjoint (chainImage (markingLoops I.marking x).chain)
      (pairRadial (liftedR L T.toTowerFay m k)))
    (hH : ArithCoh.Theta.HodgeDecompositionExistsSmooth (stepFib L T.toTowerFay m))
    (RD : RestrictData L T m I k) (K : LiftedKernels L T.toTowerFay m (L.res k)) :
    LiftedPair L T m I k :=
  let aTr := fun a ω => RD.aTr a ω
  let bTr := fun i ω => RD.bTr closurePeriods hb i ω
  let Sd := chosenSeed L T.toTowerFay m (L.res k) K (fun a => (RD.aE a).len)
    (fun a => (RD.aE a).chain) (fun a => (RD.aE a).closed) aTr (fun i => (RD.bE i).len)
    (fun i => (RD.bE i).chain) (fun i => (RD.bE i).closed) bTr (T.res k).r (T.res k).hr
    (T.res k).hr1 RD.arc.crossing
    (hL L T.toTowerFay m (L.res k) I.marking hrad hH _
      (chosenN_seed L T.toTowerFay m (L.res k) K _ _ _ aTr)
      (fun a => ⟨RD.aE a, RD.base_a a, rfl, rfl⟩) RD.bE RD.base_b bTr _ _ _ RD.arc.crossing
      RD.arc_cut)
  { Sd := Sd
    old :=
      { aE := RD.aE
        bE := RD.bE
        base_a := RD.base_a
        base_b := RD.base_b
        fay_a := fun _ => ⟨rfl, rfl⟩
        fay_b := fun _ => ⟨rfl, rfl⟩ }
    arc := { RD.arc with periods := fun _ => rfl }
    arc_lift := RD.arc_lift
    arc_cut := RD.arc_cut }

/-! ### The step inputs from `LevelAnalytic3` -/

/-- The step inputs at index `m` (as `StepGood`, with lattice periods (γ′)). -/
def StepGood3 (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ) : Prop :=
  ∃ bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m),
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew ∧
    LevelPeriodSymm L T.toTowerFay m ∧ LevelAreaBasis L T.toTowerFay m ∧
    LevelLatticePeriods L T.toTowerFay m ∧
    ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁ L.he₂
        L.hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂
        L.he₁ L.he₂ L.hcharts)) bNew.toImmersedLoop = 0 ∧
    ∀ k, Nonempty (LiftedKernels L T.toTowerFay m (L.res k))

/-- **The step inputs hold eventually on every `TowerFay3` level** (unconditionally). -/
theorem eventually_step3 (L : TowerLevel g (d + 1)) (T : TowerFay3 L) :
    ∀ᶠ m in atTop, StepGood3 L T.toTowerFay2 m := by
  obtain ⟨h1, h2, h3⟩ := TowerDualForms.levelAnalytic3_proved L T
  filter_upwards [neckClosing L T.toTowerFay2, eventually_closure_spin L T.toTowerFay2, h1, h2, h3,
    eventually_all.mpr fun k => kernelSewing L T.toTowerFay (L.res k) (T.res k)]
    with m ⟨bNew, hb⟩ hs a1 a2 a3 hK
  exact ⟨bNew, hb, a1, a2, a3, hs bNew hb, hK⟩

/-- The chosen index of the step. -/
def stepIndex3 (L : TowerLevel g (d + 1)) (T : TowerFay3 L) : ℕ :=
  (eventually_step3 L T).exists.choose

theorem stepIndex3_spec (L : TowerLevel g (d + 1)) (T : TowerFay3 L) :
    StepGood3 L T.toTowerFay2 (stepIndex3 L T) :=
  (eventually_step3 L T).exists.choose_spec

/-- The characteristic of `stepInput3` vanishes when the closure has spin value `0`. -/
theorem stepInput3_char (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m)) (hb) (h1 h2 h3)
    (hq : ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁ L.he₂
        L.hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂
        L.he₁ L.he₂ L.hcharts)) bNew.toImmersedLoop = 0) :
    (stepInput3 closurePeriods L T m bNew hb h1 h2 h3).char L.Q = 0 :=
  (char_eq_zero_iff _ L.Q T.hε).mpr hq

/-- The plumbing parameter of the route-D step. -/
abbrev param3 (L : TowerLevel g (d + 1)) (T : TowerFay3 L) : Parameter :=
  stepParam L T.toTowerFay (stepIndex3 L T)

/-- **The inductive step of the route-D data** `TowerFay3 L → TowerFay3 (L.step τ)`,
`τ = param3 L T`, from the radial coupling residual alone (all other step inputs proved). -/
def next3R (hL : LiftBilinearMarkedR) (L : TowerLevel g (d + 1)) (T : TowerFay3 L) :
    TowerFay3 (L.step (param3 L T)) :=
  let m := stepIndex3 L T
  let h := stepIndex3_spec L T
  let bNew := h.choose
  let hb := h.choose_spec.1
  let I := stepInput3 closurePeriods L T.toTowerFay2 m bNew hb h.choose_spec.2.1
    h.choose_spec.2.2.1 h.choose_spec.2.2.2.1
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

end ArithCoh.Jorgenson.Degeneration.TowerFayFinal
