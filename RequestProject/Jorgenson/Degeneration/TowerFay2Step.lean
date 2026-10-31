module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Data

/-!
# The inductive step of the redesigned tower data `TowerFay2`

Let `L : TowerLevel g (d + 1)` carry `T : TowerFay2 L`. On the `m`-th plumbing fibre:

## The fibre marking (proved from named residuals)

* the new B-loop is a **neck closure** `bNew` of the base arc `T.arcs.arcB` (residual
  `NeckClosing`: eventually such closures exist — the generalization of pair 0's `b1Chain`,
  `b1Loop`); its periods on every fibre differential are Codex's crossing periods (residual
  `ClosurePeriods`: Cauchy invariance along the arc via `ArcDatum.periods`, reparametrization of the
  neck crossing); its spin value is `0` by **`T.arcs.arcB_spin`** (`eventually_closure_spin`);
* the old loops are `T.oldB` (compatibility is a field), so with the analytic residuals (α′)
  `LevelPeriodSymm`, (β′) `LevelAreaBasis`, (γ″) `LevelAbelJacobiMod` we get the input
  `stepInput` and **`eventualFibreMarkings2`** (`EventualFibreMarkings` of every `TowerFay2` level).

## The next level's data (proved from named residuals)

For the input `I` (old loops `T.oldB`, new B-loop a closure):
* `RestrictData L T m I k` (residual `StepRestrict`, pure point-set geometry): the loops of
  `I.marking` as exterior loops of the lifted pair `secondLevelCharts τ (L.res k)`, and the lift of
  the arc `T.arcs.arcR k` (`IsLiftOf`) with the cut-surface condition against `I.marking`;
* `aTr`, `bTr` (proved): their chains have Codex's A- and B-periods on every fibre differential;
* `chosenSeed` (proved, as `liftCompletion_of_chosen` but with **prescribed** chains): from the
  sewn kernels (`kernelSewing`, proved) the lifted seed data whose old chains are *literally* these
  loop chains and whose crossing arc is the lifted arc, given the bilinear coupling (residual
  **`LiftBilinearMarked`**: Riemann's third-kind bilinear relation for the marking's own B-loops
  and a crossing arc in the cut surface; it follows from `LiftCompletion.LiftBilinear`);
* `stepPair`: lifted seeds, compatible old loops (`fay_a`, `fay_b` by `rfl`) and the lifted arc
  datum (`periods` by `rfl`);
* the remaining arc conditions at the next level (residual `StepArcProps`: spin evenness of the
  lifted arcs and avoidance/disjointness, pure geometry/topology of lifts away from the neck).

Main results: `stepOf2`, `next2 : TowerFay2 (L.step (stepParam …))`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.LiftCompletion

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- The `m`-th plumbing fibre atlas of a level. -/
abbrev stepFib (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :
    FiniteHolAtlas (Fiber L.B (stepParam L T m)) :=
  plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond

/-- The `k`-th reserved pair read on the `m`-th fibre. -/
abbrev liftedR (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (k : Fin d) :
    BaseCharts (Fiber L.B (stepParam L T m)) :=
  secondLevelCharts (stepParam L T m) (L.res k)

/-! ### The new B-loop -/

/-- **Residual (neck closure of the base arc).** Eventually in `m`, the base arc of a `TowerFay2`
level has an embedded neck closure on the `m`-th fibre (the general form of pair 0's
`b1Chain`/`b1Loop`: C¹ junctions from the radial directions, embeddedness from injectivity of the
arc, its avoidance of the radial cut segments and monotonicity of the neck crossing). -/
def NeckClosing : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay2 L), ∀ᶠ m in atTop,
    ∃ bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew

/-- **Residual (periods of a neck closure).** A neck closure of the base arc has, on every
differential of the fibre, the period of Codex's crossing B-cycle (the arc has the periods of
`T.base.P.crossing.chain` on exterior differentials, `ArcDatum.periods`; the neck segment is a
reparametrization of Codex's `neckCrossing`). -/
def ClosurePeriods : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m)),
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
      ∀ ω : Differential (stepFib L T.toTowerFay m) ℂ, bNew.chain.integral ω =
        (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m (Sum.inr ())).integral ω

/-- **Residual (the analytic conditions on Codex's fibre forms)** for every `TowerFay2` level:
eventually (α′) symmetry of Codex's period matrix, (β′) the area identity on Codex's basis, and
(γ″) an Abel–Jacobi map modulo the period lattice. -/
def LevelAnalytic2 : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay2 L),
    (∀ᶠ m in atTop, LevelPeriodSymm L T.toTowerFay m) ∧
      (∀ᶠ m in atTop, LevelAreaBasis L T.toTowerFay m) ∧
      ∀ᶠ m in atTop, LevelAbelJacobiMod L T.toTowerFay m

/-- **The spin value of every neck closure of the base arc is eventually `0`** (from the field
`arcB_spin`: the parameters of the base seeds are `parameterValue (m + c)`). -/
theorem eventually_closure_spin (L : TowerLevel g d) (T : TowerFay2 L) :
    ∀ᶠ m in atTop, ∀ bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
        ArithCoh.Theta.spinQuadratic _
          (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁
            L.he₂ L.hcharts))
          (spinData_spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂
            L.he₁ L.he₂ L.hcharts))
          bNew.toImmersedLoop = 0 := by
  filter_upwards [(tendsto_add_atTop_nat (commonCutoff (PairZero.nseedRegions T.base.N))).eventually
    T.arcs.arcB_spin] with m hm
  exact fun bNew hb => hm _ rfl bNew hb

/-- Crossing periods of a closure (on Codex's forms). -/
theorem crossingPeriods_of_closes (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L)
    (m : ℕ) (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m))
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew) :
    CrossingPeriods L.hcharts L.he₁ L.he₂ T.base.N T.base.P m bNew :=
  fun _ => hP L T m bNew hb _

/-- **The fibre-marking input of the step**: old loops `T.oldB`, a neck closure as new B-loop. -/
def stepInput (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m))
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew)
    (h1 : LevelPeriodSymm L T.toTowerFay m) (h2 : LevelAreaBasis L T.toTowerFay m)
    (h3 : LevelAbelJacobiMod L T.toTowerFay m) :
    FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m :=
  mkInput T.base.F T.oldB m bNew (crossingPeriods_of_closes hP L T m bNew hb) h1 h2
    (levelLatticePeriods_of L T.toTowerFay m h3)

theorem stepInput_aE (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m)) (hb) (h1 h2 h3) :
    (stepInput hP L T m bNew hb h1 h2 h3).aE = T.oldB.aE := rfl

theorem stepInput_bE (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m)) (hb) (h1 h2 h3) :
    (stepInput hP L T m bNew hb h1 h2 h3).bE = T.oldB.bE := rfl

theorem stepInput_bNew (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m)) (hb) (h1 h2 h3) :
    (stepInput hP L T m bNew hb h1 h2 h3).bNew = bNew := rfl

/-- The characteristic of the step input vanishes when the closure has spin value `0`. -/
theorem stepInput_char (hP : ClosurePeriods) (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m)) (hb) (h1 h2 h3)
    (hq : ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁ L.he₂
        L.hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂
        L.he₁ L.he₂ L.hcharts)) bNew.toImmersedLoop = 0) :
    (stepInput hP L T m bNew hb h1 h2 h3).char L.Q = 0 :=
  (char_eq_zero_iff _ L.Q T.hε).mpr hq

/-- **Eventual fibre markings of every `TowerFay2` level** (the `MarkingLift` statement for the
redesigned data), from the analytic residuals, the neck closures and their periods. -/
theorem eventualFibreMarkings2 (hN : NeckClosing) (hP : ClosurePeriods) (hA : LevelAnalytic2)
    (L : TowerLevel g d) (T : TowerFay2 L) : EventualFibreMarkings L T.toTowerFay := by
  obtain ⟨h1, h2, h3⟩ := hA L T
  refine eventualFibreMarkings_of L T.toTowerFay ⟨T.oldB⟩ h1 h2
    (h3.mono fun m h => levelLatticePeriods_of L _ m h) ?_
  filter_upwards [hN L T, eventually_closure_spin L T] with m ⟨bNew, hb⟩ hs
  exact ⟨bNew, crossingPeriods_of_closes hP L T m bNew hb, hs bNew hb⟩

/-! ### Restricted loops and lifted arcs -/

/-- `B` is the lift of the arc `A` of the level to the fibre: the same segments in the exterior
charts. -/
def IsLiftOf {L : TowerLevel g d} {T : TowerFay L} {m : ℕ} {R : BaseCharts L.X}
    {R' : BaseCharts (Fiber L.B (stepParam L T m))} {r r' : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
    {hr' : 1 / 4 < r'} {hr1' : r' < 1}
    (A' : ArcGeom (stepFib L T m) R' r' hr' hr1') (A : ArcGeom L.S R r hr hr1) : Prop :=
  ∃ h : A'.n = A.n, ∀ j : Fin (A.n + 1),
    A'.chain.index (Fin.cast (congrArg (· + 1) h.symm) j) = Sum.inl (A.chain.index j) ∧
      A'.chain.curve (Fin.cast (congrArg (· + 1) h.symm) j) = A.chain.curve j

/-- **The restriction data of the `k`-th reserved pair** for a fibre-marking input `I` at index
`m`: the loops of `I.marking` as exterior loops of the lifted pair, and the lifted arc of the
`k`-th reserved pair, lying in the cut surface of `I.marking`. -/
structure RestrictData (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (k : Fin d) where
  aE : L.ι ⊕ Unit → ArithCoh.Theta.EmbeddedLoop (openAtlas (stepFib L T.toTowerFay m)
    (liftedR L T.toTowerFay m k).exterior (liftedR L T.toTowerFay m k).exterior_nonempty)
  bE : L.ι ⊕ Unit → ArithCoh.Theta.EmbeddedLoop (openAtlas (stepFib L T.toTowerFay m)
    (liftedR L T.toTowerFay m k).exterior (liftedR L T.toTowerFay m k).exterior_nonempty)
  base_a : ∀ i, I.marking.a i = toBaseLoop _ _ _ (aE i)
  base_b : ∀ i, I.marking.b i = toBaseLoop _ _ _ (bE i)
  arc : ArcGeom (stepFib L T.toTowerFay m) (liftedR L T.toTowerFay m k) (T.res k).r
    (T.res k).hr (T.res k).hr1
  arc_lift : IsLiftOf arc (T.arcs.arcR k).toArcGeom
  arc_cut : ∀ i, Disjoint arc.image (loopImage (I.marking.a i)) ∧
    Disjoint arc.image (loopImage (I.marking.b i))

/-- **Residual (restriction to the lifted exteriors; point-set geometry).** For the input built
on the old loops `T.oldB` and a neck closure of the base arc, every loop of `I.marking` lies in the
exterior of every lifted reserved pair (old loops: `T.oldR k`; core: the neck avoids the lifted
charts; `bNew`: `arcB_avoid` and the neck), and the reserved arcs lift (they avoid the marked
charts of `L.B`, `arcR_avoidB`) into the cut surface (`arcR_cut`, `arcs_disjoint`, neck). -/
def StepRestrict : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m),
    I.aE = T.oldB.aE → I.bE = T.oldB.bE →
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew →
      ∀ k, Nonempty (RestrictData L T m I k)

section Transfer

variable {L : TowerLevel g d} {T : TowerFay2 L} {m : ℕ}
  {I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m} {k : Fin d}

/-- The restricted A-loops have Codex's A-periods on every fibre differential. -/
theorem RestrictData.aTr (RD : RestrictData L T m I k) (a : L.ι ⊕ Unit)
    (ω : Differential (stepFib L T.toTowerFay m) ℂ) :
    (RD.aE a).chain.integral (restrict ω (liftedR L T.toTowerFay m k).exterior
        (liftedR L T.toTowerFay m k).exterior_nonempty) =
      (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω := by
  have e : (RD.aE a).chain.integral (restrict ω (liftedR L T.toTowerFay m k).exterior
      (liftedR L T.toTowerFay m k).exterior_nonempty) = (I.marking.a a).chain.integral ω := by
    rw [RD.base_a a]; rfl
  rw [e]
  cases a with
  | inl a =>
    obtain ⟨h, hc⟩ := I.fay_a a
    exact exteriorChartChain_integral_cast L.B (T.base.N.parameter m) L.S L.hcharts _ _ h _ _ hc ω
  | inr u => cases u; rfl

/-- The restricted B-loops have Codex's B-periods on every fibre differential (for the new
B-loop: `ClosurePeriods`). -/
theorem RestrictData.bTr (hP : ClosurePeriods) (RD : RestrictData L T m I k)
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew)
    (i : L.ι ⊕ Unit) (ω : Differential (stepFib L T.toTowerFay m) ℂ) :
    (RD.bE i).chain.integral (restrict ω (liftedR L T.toTowerFay m k).exterior
        (liftedR L T.toTowerFay m k).exterior_nonempty) =
      (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i).integral ω := by
  have e : (RD.bE i).chain.integral (restrict ω (liftedR L T.toTowerFay m k).exterior
      (liftedR L T.toTowerFay m k).exterior_nonempty) = (I.marking.b i).chain.integral ω := by
    rw [RD.base_b i]; rfl
  rw [e]
  cases i with
  | inl i =>
    obtain ⟨h, hc⟩ := I.fay_b i
    exact exteriorChartChain_integral_cast L.B (T.base.N.parameter m) L.S L.hcharts _ _ h _ _ hc ω
  | inr u => cases u; exact hP L T m I.bNew hb ω

theorem RestrictData.aClosed (RD : RestrictData L T m I k) (a : L.ι ⊕ Unit) :
    (RD.aE a).chain.finish = (RD.aE a).chain.start := (RD.aE a).closed

theorem RestrictData.bClosed (RD : RestrictData L T m I k) (i : L.ι ⊕ Unit) :
    (RD.bE i).chain.finish = (RD.bE i).chain.start := (RD.bE i).closed

end Transfer

/-! ### Lifted seed data with prescribed chains -/

section Chosen

variable (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)

/-- Codex's forms are A-normalized along chains with Codex's A-periods. -/
theorem chosen_hAn (aSeg : L.ι ⊕ Unit → ℕ)
    (aChain : ∀ a, ChartChain (openAtlas (stepFib L T m) (secondLevelCharts (stepParam L T m) R).exterior
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty) (aSeg a))
    (aTr : ∀ a (ω : Differential (stepFib L T m) ℂ),
      (aChain a).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω) :
    ∀ a b, (aChain a).integral
      (restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m b)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) = if a = b then 1 else 0 := by
  intro a b
  rw [aTr]
  exact TowerFay.a_periods L T m a b

/-- **The normalized seed collection with prescribed A-chains** (A-normalization of the sewn
kernels along the given chains). -/
def chosenN (K : LiftedKernels L T m R) (aSeg : L.ι ⊕ Unit → ℕ)
    (aChain : ∀ a, ChartChain (openAtlas (stepFib L T m) (secondLevelCharts (stepParam L T m) R).exterior
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty) (aSeg a))
    (aClosed : ∀ a, (aChain a).finish = (aChain a).start)
    (aTr : ∀ a (ω : Differential (stepFib L T m) ℂ),
      (aChain a).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω) :
    NormalizedSeedCollection (ι := L.ι ⊕ Unit) (secondLevelCharts (stepParam L T m) R)
      (stepFib L T m) (Sum.inl R.r₁) (Sum.inl R.r₂) :=
  normalizeFamily K.data (T.base.N.form L.hcharts L.hfirst L.hsecond m) aSeg aChain
    (chosen_hAn L T m R aSeg aChain aTr) aClosed K.seedResidues

theorem chosenN_seed (K : LiftedKernels L T m R) (aSeg aChain aClosed aTr) (a : L.ι ⊕ Unit) :
    ((chosenN L T m R K aSeg aChain aClosed aTr).data (Sum.inl a)).seed =
      restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty :=
  normalizeFamily_seed_inl K.data _ aSeg aChain (chosen_hAn L T m R aSeg aChain aTr) K.firstKind
    aClosed K.seedResidues a

/-- **Lifted seed data with prescribed old chains and prescribed crossing arc**, given the
bilinear coupling of the normalized third-kind seed along the prescribed B-chains. -/
def chosenSeed (K : LiftedKernels L T m R) (aSeg : L.ι ⊕ Unit → ℕ)
    (aChain : ∀ a, ChartChain (openAtlas (stepFib L T m) (secondLevelCharts (stepParam L T m) R).exterior
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty) (aSeg a))
    (aClosed : ∀ a, (aChain a).finish = (aChain a).start)
    (aTr : ∀ a (ω : Differential (stepFib L T m) ℂ),
      (aChain a).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω)
    (bSeg : L.ι ⊕ Unit → ℕ)
    (bChain : ∀ i, ChartChain (openAtlas (stepFib L T m) (secondLevelCharts (stepParam L T m) R).exterior
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty) (bSeg i))
    (bClosed : ∀ i, (bChain i).finish = (bChain i).start)
    (bTr : ∀ i (ω : Differential (stepFib L T m) ℂ),
      (bChain i).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i).integral ω)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
    (c : CrossingArc (secondLevelCharts (stepParam L T m) R) (stepFib L T m) r hr hr1)
    (hcoup : ∀ i, (bChain i).integral
        ((chosenN L T m R K aSeg aChain aClosed aTr).data (Sum.inr ())).seed =
      c.chain.integral ((chosenN L T m R K aSeg aChain aClosed aTr).data (Sum.inl i)).seed +
        regularCrossingLimit ((chosenN L T m R K aSeg aChain aClosed aTr).fixed
          (Sum.inl i)).seedCoefficients r) :
    LiftedSeedFay L T m R where
  N := chosenN L T m R K aSeg aChain aClosed aTr
  F := firstKindOfExpansion _ aSeg aChain (chosen_hAn L T m R aSeg aChain aTr)
    (extendsRegular (K.data (Sum.inr ())).first_chart (K.data (Sum.inr ())).second_chart)
    (fun η i z hz => fibre_expansion L T m _ aSeg aChain aTr η i z hz)
  r := r
  hr := hr
  hr1 := hr1
  P :=
    { oldSegments := bSeg
      oldB := bChain
      oldB_closed := bClosed
      crossing := c
      bilinearCoupling := hcoup }
  hΩ := by
    funext i j
    change (bChain i).integral ((chosenN L T m R K aSeg aChain aClosed aTr).data (Sum.inl j)).seed = _
    rw [chosenN_seed, bTr]
    rfl

end Chosen

/-- **Residual (third-kind bilinear coupling for the marking's own B-loops).** On the `m`-th
fibre, for a normalized seed collection w.r.t. a lifted reserved pair whose first-kind seeds are
Codex's forms and whose A-chains are the chains of exterior loops of a symplectic marking `mF`,
and for B-chains which are the chains of the exterior B-loops of `mF`: every crossing arc in the
cut surface of `mF` satisfies the bilinear coupling (Riemann's relation
`∫_{B_i} ω₃ = ∫_{p₂}^{p₁} ω_i`, the path in the cut surface). This is the special case of
`LiftCompletion.LiftBilinear` with the chains of the marking (`liftBilinearMarked_of`). -/
def LiftBilinearMarked : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)
    (mF : ArithCoh.Theta.SymplecticMarking (stepFib L T m) (L.ι ⊕ Unit))
    (N : NormalizedSeedCollection (ι := L.ι ⊕ Unit) (secondLevelCharts (stepParam L T m) R)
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

/-- `LiftBilinear` (all chains with Codex's B-periods, some crossing arc) gives the coupling for
the marking's chains **with the arc it provides**; `LiftBilinearMarked` asks it for every arc in
the cut surface. (The two agree up to the choice of the arc: the arc term only depends on the
class of the arc in the cut surface.) Record of the relation: `LiftBilinear` provides the
existential version. -/
theorem exists_coupling_of_liftBilinear (hB : LiftBilinear) {g d : ℕ} (L : TowerLevel g d)
    (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)
    (N : NormalizedSeedCollection (ι := L.ι ⊕ Unit) (secondLevelCharts (stepParam L T m) R)
      (stepFib L T m) (Sum.inl R.r₁) (Sum.inl R.r₂))
    (hNseed : ∀ a, (N.data (Sum.inl a)).seed =
      restrict (T.base.N.form L.hcharts L.hfirst L.hsecond m a)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty)
    (hA : ∀ a (ω : Differential (stepFib L T m) ℂ),
      (N.oldA a).integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
        (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral ω)
    (bE : L.ι ⊕ Unit → ArithCoh.Theta.EmbeddedLoop (openAtlas (stepFib L T m)
        (secondLevelCharts (stepParam L T m) R).exterior
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty))
    (bTr : ∀ i (ω : Differential (stepFib L T m) ℂ),
        (bE i).chain.integral (restrict ω (secondLevelCharts (stepParam L T m) R).exterior
          (secondLevelCharts (stepParam L T m) R).exterior_nonempty) =
          (T.base.N.bCycles T.base.P L.hcharts L.hfirst L.hsecond m i).integral ω) :
    ∃ (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
      (c : CrossingArc (secondLevelCharts (stepParam L T m) R) (stepFib L T m) r hr hr1),
      ∀ i, (bE i).chain.integral (N.data (Sum.inr ())).seed =
        c.chain.integral (N.data (Sum.inl i)).seed +
          regularCrossingLimit (N.fixed (Sum.inl i)).seedCoefficients r :=
  hB L T m R N hNseed hA (fun i => (bE i).len) (fun i => (bE i).chain) (fun i => (bE i).closed)
    bTr

/-! ### One lifted pair -/

/-- **The data of one lifted pair** at the step: lifted seed data, the loops of `I.marking` as its
compatible old loops, and the lifted arc datum. -/
structure LiftedPair (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (k : Fin d) where
  Sd : LiftedSeedFay L T.toTowerFay m (L.res k)
  old : OldLoops Sd.N Sd.P I.marking
  arc : ArcDatum (Sd.toMarking I)
  arc_lift : IsLiftOf arc.toArcGeom (T.arcs.arcR k).toArcGeom
  arc_cut : ∀ i, Disjoint arc.image (loopImage (I.marking.a i)) ∧
    Disjoint arc.image (loopImage (I.marking.b i))

/-- **One lifted pair from the restriction data, the sewn kernels and the coupling.** -/
def stepPair (hP : ClosurePeriods) (hBM : LiftBilinearMarked) {L : TowerLevel g d}
    {T : TowerFay2 L} {m : ℕ}
    {I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m} {k : Fin d}
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew)
    (RD : RestrictData L T m I k) (K : LiftedKernels L T.toTowerFay m (L.res k)) :
    LiftedPair L T m I k :=
  let aTr := fun a ω => RD.aTr a ω
  let bTr := fun i ω => RD.bTr hP hb i ω
  let Sd := chosenSeed L T.toTowerFay m (L.res k) K (fun a => (RD.aE a).len)
    (fun a => (RD.aE a).chain) (fun a => (RD.aE a).closed) aTr (fun i => (RD.bE i).len)
    (fun i => (RD.bE i).chain) (fun i => (RD.bE i).closed) bTr (T.res k).r (T.res k).hr
    (T.res k).hr1 RD.arc.crossing
    (hBM L T.toTowerFay m (L.res k) I.marking _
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

/-! ### The next level -/

/-- The Fay data of the next level from lifted pairs (`TowerFay.stepOf`). -/
abbrev nextFay (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (hI : I.char L.Q = 0)
    (LP : ∀ k, LiftedPair L T m I k) : TowerFay (L.step (stepParam L T.toTowerFay m)) :=
  TowerFay.stepOf L T.toTowerFay m I hI fun k => (LP k).Sd

/-- The arc conditions of the next level (all fields of `ArcPackage` except the arcs and the
cut-surface conditions, which `LiftedPair` provides). -/
def NextArcProps (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (_hI : I.char L.Q = 0)
    (LP : ∀ k, LiftedPair L T m I k) : Prop :=
  ArcSpinEven (L.step (stepParam L T.toTowerFay m)).hcharts (L.step (stepParam L T.toTowerFay m)).he₁
      (L.step (stepParam L T.toTowerFay m)).he₂ (L.step (stepParam L T.toTowerFay m)).Q
      (LP 0).arc.toArcGeom ∧
    (∀ j : Fin d, ArcSpinEven (L.step (stepParam L T.toTowerFay m)).hcharts
      ((L.step (stepParam L T.toTowerFay m)).res j).hr₁
      ((L.step (stepParam L T.toTowerFay m)).res j).hr₂ (L.step (stepParam L T.toTowerFay m)).Q
      (LP j.succ).arc.toArcGeom) ∧
    (∀ j : Fin d, (LP 0).arc.image ⊆
      (((L.step (stepParam L T.toTowerFay m)).res j).R.exterior :
        Set (L.step (stepParam L T.toTowerFay m)).X)) ∧
    (∀ j : Fin d, Disjoint (LP j.succ).arc.image
      (pairSources (L.step (stepParam L T.toTowerFay m)).B)) ∧
    (∀ j l : Fin d, j ≠ l → Disjoint (LP j.succ).arc.image
      (pairSources ((L.step (stepParam L T.toTowerFay m)).res l).R)) ∧
    ((∀ j : Fin d, Disjoint (LP 0).arc.image (LP j.succ).arc.image) ∧
      ∀ j l : Fin d, j ≠ l → Disjoint (LP j.succ).arc.image (LP l.succ).arc.image)

/-- **Residual (the arc conditions at the next level; topology of lifts away from the neck).**
For lifted pairs built on the input `I` (old loops `T.oldB`, new B-loop a closure of the base
arc), the lifted arcs (`IsLiftOf` the reserved arcs of `T`) are spin even for the plumbed spin
structure (the plumbed spin structure is `L.Q` on the exterior, and the closures at the lifted
pairs are the lifts of the closures at the reserved pairs; `T.arcs.arcR_spin`), the lifted new
base arc stays in the exterior of the remaining lifted pairs, the lifted reserved arcs avoid the
lifted marked charts, and the lifted arcs are pairwise disjoint (`T.arcs.arcR_avoid`,
`T.arcs.arcs_disjoint`). -/
def StepArcProps : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (hI : I.char L.Q = 0),
    I.aE = T.oldB.aE → I.bE = T.oldB.bE →
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew →
    ∀ LP : ∀ k, LiftedPair L T m I k,
      NextArcProps L T m I hI LP

/-- **The step from explicit inputs**: lifted pairs and the arc conditions give the redesigned
Fay data of the next level. -/
def stepOf2 (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (hI : I.char L.Q = 0)
    (LP : ∀ k, LiftedPair L T m I k)
    (hprops : NextArcProps L T m I hI LP) :
    TowerFay2 (L.step (stepParam L T.toTowerFay m)) where
  toTowerFay := nextFay L T m I hI LP
  oldB := (LP 0).old
  oldR j := (LP j.succ).old
  arcs :=
    { arcB := (LP 0).arc
      arcR := fun j => (LP j.succ).arc
      arcB_spin := hprops.1
      arcR_spin := hprops.2.1
      arcB_avoid := hprops.2.2.1
      arcR_avoidB := hprops.2.2.2.1
      arcR_avoid := hprops.2.2.2.2.1
      arcB_cut := (LP 0).arc_cut
      arcR_cut := fun j => (LP j.succ).arc_cut
      arcs_disjoint := hprops.2.2.2.2.2 }

theorem stepOf2_mB (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (hI : I.char L.Q = 0)
    (LP : ∀ k, LiftedPair L T m I k) (hprops) :
    (stepOf2 L T m I hI LP hprops).mB = I.marking := rfl

/-- The residuals of the step. -/
structure StepResiduals : Prop where
  neck : NeckClosing
  periods : ClosurePeriods
  analytic : LevelAnalytic2
  restrict : StepRestrict
  bilinear : LiftBilinearMarked
  arcProps : StepArcProps

/-- The step inputs at index `m`: a closure, the analytic conditions, the spin value `0` and the
sewn kernels of every reserved pair. -/
def StepGood (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ) : Prop :=
  ∃ bNew : ArithCoh.Theta.EmbeddedLoop (stepFib L T.toTowerFay m),
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew ∧
    LevelPeriodSymm L T.toTowerFay m ∧ LevelAreaBasis L T.toTowerFay m ∧
    LevelAbelJacobiMod L T.toTowerFay m ∧
    ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂ L.he₁ L.he₂
        L.hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas L.B (T.base.N.parameter m) L.S L.Q L.e₁ L.e₂
        L.he₁ L.he₂ L.hcharts)) bNew.toImmersedLoop = 0 ∧
    ∀ k, Nonempty (LiftedKernels L T.toTowerFay m (L.res k))

/-- **The step inputs hold eventually.** -/
theorem eventually_step2 (hR : StepResiduals) (L : TowerLevel g (d + 1)) (T : TowerFay2 L) :
    ∀ᶠ m in atTop, StepGood L T m := by
  obtain ⟨h1, h2, h3⟩ := hR.analytic L T
  filter_upwards [hR.neck L T, eventually_closure_spin L T, h1, h2, h3,
    eventually_all.mpr fun k => kernelSewing L T.toTowerFay (L.res k) (T.res k)]
    with m ⟨bNew, hb⟩ hs a1 a2 a3 hK
  exact ⟨bNew, hb, a1, a2, a3, hs bNew hb, hK⟩

/-- The chosen index of the step. -/
def stepIndex2 (hR : StepResiduals) (L : TowerLevel g (d + 1)) (T : TowerFay2 L) : ℕ :=
  (eventually_step2 hR L T).exists.choose

theorem stepIndex2_spec (hR : StepResiduals) (L : TowerLevel g (d + 1)) (T : TowerFay2 L) :
    StepGood L T (stepIndex2 hR L T) :=
  (eventually_step2 hR L T).exists.choose_spec

/-- **The inductive step** `TowerFay2 L → TowerFay2 (L.step τ)`, `τ = stepParam … (stepIndex2 …)`,
from the step residuals. -/
def next2 (hR : StepResiduals) (L : TowerLevel g (d + 1)) (T : TowerFay2 L) :
    TowerFay2 (L.step (stepParam L T.toTowerFay (stepIndex2 hR L T))) :=
  let m := stepIndex2 hR L T
  let h := stepIndex2_spec hR L T
  let bNew := h.choose
  let hb := h.choose_spec.1
  let I := stepInput hR.periods L T m bNew hb h.choose_spec.2.1 h.choose_spec.2.2.1
    h.choose_spec.2.2.2.1
  let hI : I.char L.Q = 0 := stepInput_char hR.periods L T m bNew hb _ _ _
    h.choose_spec.2.2.2.2.1
  let LP : ∀ k, LiftedPair L T m I k := fun k =>
    stepPair hR.periods hR.bilinear hb
      (Classical.choice (hR.restrict L T m I rfl rfl hb k))
      (Classical.choice (h.choose_spec.2.2.2.2.2 k))
  stepOf2 L T m I hI LP (hR.arcProps L T m I hI rfl rfl hb LP)

end ArithCoh.Jorgenson.Degeneration.TowerFay2
