module

public import RequestProject.Jorgenson.Degeneration.TowerFayMember

/-!
# The inductive step of the Fay data along the plumbing tower

Let `L : TowerLevel g (d + 1)` carry Fay data `T : TowerFay L`, and let `τ = T.base.N.parameter m`
be the `m`-th Codex parameter of its base seeds. The next level is `L.step τ` (genus `g + 1`).

* **Marking and spin** (done here): a `FibreMarkingInput` `I` at index `m` with zero plumbed spin
  characteristic gives the marking `I.marking` of `(L.step τ).S` — the old exterior loops pushed
  to the fibre, extended by `(core loop, new B-loop)` — and its spin characteristic `0`
  (`I.isSpinCharacteristic_char`; the base part is `0`, the core part is NS).
* **Period matrix** (done here): by `FibreMarkingInput.bPeriodMatrix_eq` the period matrix of
  `I.marking` is Codex's B-period matrix `codexΩ L T m` of the `m`-th fibre, so seed data of the
  fibre only has to reproduce `codexΩ` (`LiftedSeedFay.toMarking`).
* **Seeds** (residual): for every reserved pair `R` of `L`, seed data of the fibre w.r.t. the
  lifted pair `secondLevelCharts τ R` with old period matrix `codexΩ L T m`
  (`LiftedSeedFay L T m R`). The residual `SeedLift` asks for these eventually in `m`, given
  seed data of `L` w.r.t. `R` itself.
* **Eventual markings** (residual): `MarkingLift`: every level with Fay data has eventual
  zero-characteristic fibre markings (`EventualFibreMarkings`). This is also exactly the `I₀`/`I₁`
  fields of the pairs.

Main results: `TowerFay.stepOf` (the step from explicit inputs), `eventually_stepInputs`,
`stepIndex`, `TowerFay.next : TowerFay (L.step (stepParam …))` from `SeedLift`, `MarkingLift`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairTower

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- The `m`-th Codex parameter of the base seeds of a level. -/
abbrev stepParam (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) : Parameter :=
  T.base.N.parameter m

/-- **Codex's B-period matrix of the `m`-th plumbing fibre** of a level. -/
def codexΩ (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :
    Matrix (L.ι ⊕ Unit) (L.ι ⊕ Unit) ℂ :=
  T.base.N.bPeriodMatrix T.base.P L.hcharts L.hfirst L.hsecond m

/-- **Lifted seed data**: seed data of the `m`-th plumbing fibre of `L` (Codex's differential
atlas) w.r.t. a reserved pair `R` of `L` read on the fibre, with old period matrix Codex's
B-period matrix `codexΩ L T m`. -/
abbrev LiftedSeedFay (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (R : ReservedCharts L.B L.S) : Type :=
  SeedFay (ι := L.ι ⊕ Unit)
    (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
    (secondLevelCharts (stepParam L T m) R) (Sum.inl R.r₁) (Sum.inl R.r₂) (codexΩ L T m)

/-- **Residual (seeds on the plumbed fibre).** For every level with Fay data and every reserved
pair `R` with seed data on the level, the `m`-th plumbing fibre eventually carries seed data
w.r.t. the lifted pair, with Codex's B-period matrix. (Genus `≥ 2` Cauchy/third-kind kernels on
the plumbed surface with poles in the lifted disks, the fixed normalized first-kind basis there,
the crossing arc through the lifted disks and the third-kind bilinear coupling.) -/
def SeedLift : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (R : ReservedCharts L.B L.S),
    SeedFay L.S R.R R.r₁ R.r₂ (ArithCoh.Theta.periodMatrix L.S T.mB) →
      ∀ᶠ m in atTop, Nonempty (LiftedSeedFay L T m R)

/-- **Residual (eventual fibre markings).** Every level with Fay data has eventual
zero-characteristic fibre markings. (Riemann bilinear relations, area identity and `H₁`
generation for the plumbed genus-`(g+1)` fibre, Cauchy invariance of the new B-loop, and the
spin value `0` of the new B-loop; for `g = 1` these are pair 0's `PZ1AreaBasis`,
`PZ1LatticePeriods`.) -/
def MarkingLift : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L), EventualFibreMarkings L T

/-- **The plumbing forms span the fibre** (Codex's `geometric_expansion`, using the fixed
normalized first-kind basis `T.base.F` of the level): every differential on the `m`-th fibre is,
as a class, the combination of Codex's normalized plumbing forms with its A-periods. This is the
input for the first-kind basis `F` of the lifted seed data (together with the extension of
regular exterior differentials across the lifted disks). -/
theorem TowerFay.geometric_expansion (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (ω : Differentials.Differential
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond) ℂ) :
    Differentials.classOf _ ω =
      ∑ j, (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m j).integral ω •
        T.base.N.geometricForm L.hcharts L.hfirst L.hsecond m j :=
  T.base.N.geometric_expansion T.base.F L.hcharts L.hfirst L.hsecond m ω

/-- Codex's plumbing forms are A-normalized on every fibre. -/
theorem TowerFay.a_periods (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (a j : L.ι ⊕ Unit) :
    (T.base.N.aCycles L.hcharts L.hfirst L.hsecond m a).integral
        (T.base.N.form L.hcharts L.hfirst L.hsecond m j) = if a = j then 1 else 0 :=
  T.base.N.a_periods L.hcharts L.hfirst L.hsecond m a j

/-- Lifted seed data has the period matrix of every fibre marking at the same index. -/
def LiftedSeedFay.toMarking {L : TowerLevel g d} {T : TowerFay L} {m : ℕ}
    {R : ReservedCharts L.B L.S} (Sd : LiftedSeedFay L T m R)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) :
    SeedFay (ι := L.ι ⊕ Unit)
      (plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond)
      (secondLevelCharts (stepParam L T m) R) (Sum.inl R.r₁) (Sum.inl R.r₂)
      (ArithCoh.Theta.periodMatrix _ I.marking) where
  N := Sd.N
  F := Sd.F
  r := Sd.r
  hr := Sd.hr
  hr1 := Sd.hr1
  P := Sd.P
  hΩ := Sd.hΩ.trans I.bPeriodMatrix_eq

/-- **The step from explicit inputs**: a zero-characteristic fibre marking at index `m` and
lifted seed data for every reserved pair give the Fay data of the next level
`L.step (stepParam L T m)`. The new marked pair is the lifted `L.res 0`, the new reserved pairs
the lifted `L.res (k+1)`. -/
def TowerFay.stepOf (L : TowerLevel g (d + 1)) (T : TowerFay L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m)
    (hI : I.char L.Q = 0) (Sd : ∀ k, LiftedSeedFay L T m (L.res k)) :
    TowerFay (L.step (stepParam L T m)) where
  mB := I.marking
  hε := hI ▸ I.isSpinCharacteristic_char L.Q
  base := (Sd 0).toMarking I
  res k := (Sd k.succ).toMarking I

theorem TowerFay.stepOf_mB (L : TowerLevel g (d + 1)) (T : TowerFay L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m)
    (hI : I.char L.Q = 0) (Sd : ∀ k, LiftedSeedFay L T m (L.res k)) :
    (TowerFay.stepOf L T m I hI Sd).mB = I.marking := rfl

/-- The inputs of the step at index `m`. -/
def StepInputs (L : TowerLevel g (d + 1)) (T : TowerFay L) (m : ℕ) : Prop :=
  (∃ I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m, I.char L.Q = 0) ∧
    ∀ k, Nonempty (LiftedSeedFay L T m (L.res k))

/-- **The step inputs hold eventually**, from the two residuals. -/
theorem eventually_stepInputs (hS : SeedLift) (L : TowerLevel g (d + 1)) (T : TowerFay L)
    (hM : EventualFibreMarkings L T) : ∀ᶠ m in atTop, StepInputs L T m :=
  hM.and (eventually_all.mpr fun k => hS L T (L.res k) (T.res k))

/-- The chosen plumbing index of the step. -/
def stepIndex (hS : SeedLift) (hM : MarkingLift) (L : TowerLevel g (d + 1)) (T : TowerFay L) :
    ℕ :=
  (eventually_stepInputs hS L T (hM L T)).exists.choose

theorem stepIndex_spec (hS : SeedLift) (hM : MarkingLift) (L : TowerLevel g (d + 1))
    (T : TowerFay L) : StepInputs L T (stepIndex hS hM L T) :=
  (eventually_stepInputs hS L T (hM L T)).exists.choose_spec

/-- **The inductive step** `TowerFay L → TowerFay (L.step τ)`, `τ = stepParam L T (stepIndex …)`,
from the residuals `SeedLift`, `MarkingLift`. -/
def TowerFay.next (hS : SeedLift) (hM : MarkingLift) (L : TowerLevel g (d + 1))
    (T : TowerFay L) : TowerFay (L.step (stepParam L T (stepIndex hS hM L T))) :=
  TowerFay.stepOf L T (stepIndex hS hM L T) (stepIndex_spec hS hM L T).1.choose
    (stepIndex_spec hS hM L T).1.choose_spec
    (fun k => Classical.choice ((stepIndex_spec hS hM L T).2 k))

end ArithCoh.Jorgenson.Degeneration.PairTower
