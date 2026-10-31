module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Step
public import RequestProject.Theta.Support.BilinearAbstract

/-!
# The analytic residuals of the tower Fay data: what reciprocity gives, and the exact residual

Context: `TowerFay2Step.StepResiduals.analytic : LevelAnalytic2` asks, eventually in `m`, for
(α′) `LevelPeriodSymm`, (β′) `LevelAreaBasis`, (γ″) `LevelAbelJacobiMod` on Codex's forms of the
`m`-th fibre, and `.bilinear : LiftBilinearMarked` for the marking built from them.

## Circularity (why the reciprocity laws cannot produce (α′), (β′))

`NondegChainMarking S κ` *extends* `ChainMarking S κ`, whose fields are (α) `holo_alt`,
(β) `inner_eq`, (γ) `generates`; the only extra field is `card_eq_genus`. The reciprocity laws
R2/R3 (`NondegChainMarking.thirdKindReciprocity`, `secondKindReciprocity`) consume such a marking
(their theta proofs use `IsSiegel m.periodMatrix`, i.e. (α), (β)). So they apply to the fibre
marking `I.marking` only *after* `I : FibreMarkingInput` is built from (α′), (β′), (γ′).

Nor does the existence of *some* non-degenerate chain marking `m'` on the fibre suffice: by (γ)
of `m'`, Codex's period functionals are an integral change `T` of those of `m'`, and (α′), (β′)
hold iff `T` is symplectic (`analytic_of_transform` for `⇐`); `T` is the intersection matrix of
Codex's loops against `m'`, a topological datum not determined by the analytic data.
(Moreover, the existence of `m'` is only known from `HodgeDecompositionExistsSmooth`.)

## Proved here

* **`fib_genus`**, **`stepFib_genus`**: the fibre has genus `card (ι ⊕ Unit)` (Codex's forms are
  a normalized spanning family) — unconditional.
* **`analytic_iff_periodMarking`**: (α′) ∧ (β′) ∧ (γ′) on the `n`-th fibre **iff** Codex's
  `2(g+1)` period functionals `codexPer n` are the functionals of a `PeriodMarking` (the
  loop-independent form of the three conditions).
* **`analytic_of_transform`**, **`levelAnalytic_of_transform`**: (α′), (β′), (γ′) from a chain
  marking `m'` of the fibre and `T ∈ Sp(2(g+1), ℤ)` with `codexPer n = T · periods(m')`.
* **`FibreMarkingInput.nondeg`**, **`FibreMarkingInput.thirdKindReciprocity`**,
  **`secondKindReciprocity`**: once built, the fibre marking is non-degenerate and satisfies R2
  and R3 — unconditional.
* **`liftBilinearMarked_reciprocity`**: in the setting of `LiftBilinearMarked`, the given fibre
  marking `mF` satisfies R2 and R3 — unconditional. (R2 is the coupling **modulo the period
  lattice** for global third-kind differentials; see the report for the remaining gaps.)
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2Analytic

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.Degeneration.FibreMarking ArithCoh.Jorgenson.Degeneration.PairTower
  ArithCoh.Jorgenson.Degeneration.MarkingLift ArithCoh.Theta.BilinearAbstract

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)

/-- Codex's B-period functionals on the `n`-th fibre. -/
abbrev fayB (n : ℕ) (i : ι ⊕ Unit) :
    ArithCoh.Theta.holForms (fibAt hcharts he₁ he₂ N n) →ₗ[ℂ] ℂ :=
  ArithCoh.Theta.chartChainIntegral _ (N.bCycles D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n i)

/-- **Codex's `2(g+1)` period functionals** `(A_a)_a ⊕ (B_i)_i` of the `n`-th fibre. -/
def codexPer (n : ℕ) : (ι ⊕ Unit) ⊕ (ι ⊕ Unit) →
    (ArithCoh.Theta.holForms (fibAt hcharts he₁ he₂ N n) →ₗ[ℂ] ℂ) :=
  Sum.elim (fayA hcharts he₁ he₂ N n) (fayB hcharts he₁ he₂ N D n)

theorem fayA_w (n : ℕ) (a j : ι ⊕ Unit) :
    fayA hcharts he₁ he₂ N n a (fayW hcharts he₁ he₂ N n j) = if a = j then 1 else 0 := by
  rw [ArithCoh.Theta.chartChainIntegral_differentialToHolForm]
  exact N.a_periods hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n a j

theorem fayB_w (n : ℕ) (i j : ι ⊕ Unit) :
    fayB hcharts he₁ he₂ N D n i (fayW hcharts he₁ he₂ N n j) = fayΩ hcharts he₁ he₂ N D n i j := by
  rw [ArithCoh.Theta.chartChainIntegral_differentialToHolForm]
  rfl

/-- **The `n`-th fibre has genus `card (ι ⊕ Unit)`** (unconditional). -/
theorem fib_genus (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA) (n : ℕ) :
    ArithCoh.Theta.genus (fibAt hcharts he₁ he₂ N n) = Fintype.card (ι ⊕ Unit) :=
  genus_eq_card_of_spanning _ _ (fay_spans hcharts he₁ he₂ N F n) (fayA_w hcharts he₁ he₂ N n)

/-- **(α′), (β′), (γ′) from a period marking with Codex's functionals.** -/
theorem analytic_of_periodMarking (n : ℕ)
    (p : ArithCoh.Theta.PeriodMarking (fibAt hcharts he₁ he₂ N n) (ι ⊕ Unit))
    (hp : ∀ x, p.P x = codexPer hcharts he₁ he₂ N D n x) :
    PeriodSymm hcharts he₁ he₂ N D n ∧ AreaBasis hcharts he₁ he₂ N D n ∧
      LatticePeriods hcharts he₁ he₂ N D n := by
  have hαw : ∀ a j, p.P (Sum.inl a) (fayW hcharts he₁ he₂ N n j) = if a = j then 1 else 0 :=
    fun a j => by rw [hp]; exact fayA_w hcharts he₁ he₂ N n a j
  have hβw : ∀ i j, p.P (Sum.inr i) (fayW hcharts he₁ he₂ N n j) =
      fayΩ hcharts he₁ he₂ N D n i j :=
    fun i j => by rw [hp]; exact fayB_w hcharts he₁ he₂ N D n i j
  refine ⟨fun i j => symm_of_holoAlt hαw hβw (fun f g => p.holo_alt f g) i j,
    fun Pt j k => area_of_innerEq hαw hβw (fun Q f g => p.inner_eq Q f g) Pt j k, fun γ => ?_⟩
  obtain ⟨c, hc⟩ := p.generates γ
  refine ⟨fun i => c (Sum.inl i), fun i => c (Sum.inr i), fun j => ?_⟩
  rw [← ArithCoh.Theta.chainIntegral_differentialToHolForm]
  refine lattice_of_generates hαw hβw (ArithCoh.Theta.chainIntegral _ γ)
    (fun i => c (Sum.inl i)) (fun i => c (Sum.inr i)) (fun f => ?_) j
  rw [hc f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]

/-- **Codex's functionals form a period marking under (α′), (β′), (γ′).** -/
def periodMarkingOf (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA) (n : ℕ)
    (h1 : PeriodSymm hcharts he₁ he₂ N D n) (h2 : AreaBasis hcharts he₁ he₂ N D n)
    (h3 : LatticePeriods hcharts he₁ he₂ N D n) :
    ArithCoh.Theta.PeriodMarking (fibAt hcharts he₁ he₂ N n) (ι ⊕ Unit) where
  P := codexPer hcharts he₁ he₂ N D n
  mem x := by
    rcases x with a | i
    · exact ArithCoh.Theta.chainIntegral_mem_loopPeriods
        ⟨_, N.aCycles hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n a,
          N.aCycles_closed hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n a⟩
    · exact ArithCoh.Theta.chainIntegral_mem_loopPeriods
        ⟨_, N.bCycles D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n i,
          N.bCycles_closed D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n i⟩
  holo_alt f g :=
    holoAlt_of_symm (fay_spans hcharts he₁ he₂ N F n) (fayA_w hcharts he₁ he₂ N n)
      (fayB_w hcharts he₁ he₂ N D n) h1 f g
  inner_eq Q f g :=
    innerEq_of_area (fay_spans hcharts he₁ he₂ N F n) (fayA_w hcharts he₁ he₂ N n)
      (fayB_w hcharts he₁ he₂ N D n) h2 Q f g
  generates γ := by
    obtain ⟨p, q, h⟩ := h3 γ
    refine ⟨Sum.elim p q, fun f => ?_⟩
    rw [generates_of_lattice (fay_spans hcharts he₁ he₂ N F n) (fayA_w hcharts he₁ he₂ N n)
      (fayB_w hcharts he₁ he₂ N D n) (ArithCoh.Theta.chainIntegral _ γ) p q
      (fun j => by rw [ArithCoh.Theta.chainIntegral_differentialToHolForm]; exact h j) f]
    conv_rhs => rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl

/-- **The exact loop-independent form of the analytic residual.** -/
theorem analytic_iff_periodMarking
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA) (n : ℕ) :
    (PeriodSymm hcharts he₁ he₂ N D n ∧ AreaBasis hcharts he₁ he₂ N D n ∧
      LatticePeriods hcharts he₁ he₂ N D n) ↔
    ∃ p : ArithCoh.Theta.PeriodMarking (fibAt hcharts he₁ he₂ N n) (ι ⊕ Unit),
      ∀ x, p.P x = codexPer hcharts he₁ he₂ N D n x :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨periodMarkingOf hcharts he₁ he₂ N D F n h1 h2 h3, fun _ => rfl⟩,
    fun ⟨p, hp⟩ => analytic_of_periodMarking hcharts he₁ he₂ N D n p hp⟩

/-- **(α′), (β′), (γ′) from a symplectic integral change of the periods of a chain marking.** -/
theorem analytic_of_transform (n : ℕ)
    (m' : ArithCoh.Theta.ChainMarking (fibAt hcharts he₁ he₂ N n) (ι ⊕ Unit))
    (T : Matrix ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ((ι ⊕ Unit) ⊕ (ι ⊕ Unit)) ℤ)
    (hT : T ∈ Matrix.symplecticGroup (ι ⊕ Unit) ℤ)
    (h : ∀ x, codexPer hcharts he₁ he₂ N D n x = (m'.toPeriodMarking.transform T hT).P x) :
    PeriodSymm hcharts he₁ he₂ N D n ∧ AreaBasis hcharts he₁ he₂ N D n ∧
      LatticePeriods hcharts he₁ he₂ N D n :=
  analytic_of_periodMarking hcharts he₁ he₂ N D n _ fun x => (h x).symm

variable {hcharts he₁ he₂ N D} [PreconnectedSpace X]

/-- **The fibre marking of an input is non-degenerate** (unconditional genus count). -/
def _root_.ArithCoh.Jorgenson.Degeneration.FibreMarking.FibreMarkingInput.nondeg
    {m : ArithCoh.Theta.SymplecticMarking S ι} {n : ℕ}
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    ArithCoh.Theta.NondegChainMarking (fibAt hcharts he₁ he₂ N n) (ι ⊕ Unit) :=
  I.marking.toNondegChainMarking (fib_genus hcharts he₁ he₂ N F n)

/-- **R2 for the fibre marking.** -/
theorem _root_.ArithCoh.Jorgenson.Degeneration.FibreMarking.FibreMarkingInput.thirdKindReciprocity
    {m : ArithCoh.Theta.SymplecticMarking S ι} {n : ℕ}
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    ArithCoh.Theta.Reciprocity.ThirdKindReciprocity (I.nondeg F) :=
  (I.nondeg F).thirdKindReciprocity

/-- **R3 for the fibre marking.** -/
theorem _root_.ArithCoh.Jorgenson.Degeneration.FibreMarking.FibreMarkingInput.secondKindReciprocity
    {m : ArithCoh.Theta.SymplecticMarking S ι} {n : ℕ}
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (I : FibreMarkingInput hcharts he₁ he₂ N D m n) :
    ArithCoh.Theta.Reciprocity.SecondKindReciprocity (I.nondeg F) :=
  (I.nondeg F).secondKindReciprocity

end Fibre

/-! ### Tower levels -/

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

open ArithCoh.Jorgenson.Degeneration.TowerFay2

/-- Codex's period functionals on the `m`-th fibre of a level. -/
abbrev levelPer (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :=
  codexPer L.hcharts L.he₁ L.he₂ T.base.N T.base.P m

/-- **The `m`-th fibre of a level has genus `g + 1 = card (ι ⊕ Unit)`.** -/
theorem stepFib_genus (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :
    ArithCoh.Theta.genus (stepFib L T m) = Fintype.card (L.ι ⊕ Unit) :=
  fib_genus L.hcharts L.he₁ L.he₂ T.base.N T.base.F m

/-- **The analytic residual of a level, loop-independently**: (α′) ∧ (β′) ∧ (γ′) at `m` iff
Codex's functionals form a period marking. -/
theorem levelAnalytic_iff (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :
    (LevelPeriodSymm L T m ∧ LevelAreaBasis L T m ∧ LevelLatticePeriods L T m) ↔
    ∃ p : ArithCoh.Theta.PeriodMarking (stepFib L T m) (L.ι ⊕ Unit),
      ∀ x, p.P x = levelPer L T m x :=
  analytic_iff_periodMarking L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.base.F m

/-- **(α′), (β′), (γ′) on a level from a chain marking of the fibre and a symplectic change.** -/
theorem levelAnalytic_of_transform (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (m' : ArithCoh.Theta.ChainMarking (stepFib L T m) (L.ι ⊕ Unit))
    (Tm : Matrix ((L.ι ⊕ Unit) ⊕ (L.ι ⊕ Unit)) ((L.ι ⊕ Unit) ⊕ (L.ι ⊕ Unit)) ℤ)
    (hT : Tm ∈ Matrix.symplecticGroup (L.ι ⊕ Unit) ℤ)
    (h : ∀ x, levelPer L T m x = (m'.toPeriodMarking.transform Tm hT).P x) :
    LevelPeriodSymm L T m ∧ LevelAreaBasis L T m ∧ LevelLatticePeriods L T m :=
  analytic_of_transform L.hcharts L.he₁ L.he₂ T.base.N T.base.P m m' Tm hT h

/-- **(c) Reciprocity in the setting of `LiftBilinearMarked`**: every symplectic marking `mF` of
the `m`-th fibre (as quantified in `LiftBilinearMarked`) is non-degenerate and satisfies R2 and
R3 (unconditional). -/
theorem liftBilinearMarked_reciprocity (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (mF : ArithCoh.Theta.SymplecticMarking (stepFib L T m) (L.ι ⊕ Unit)) :
    ArithCoh.Theta.Reciprocity.ThirdKindReciprocity
        (mF.toNondegChainMarking (stepFib_genus L T m)) ∧
      ArithCoh.Theta.Reciprocity.SecondKindReciprocity
        (mF.toNondegChainMarking (stepFib_genus L T m)) :=
  ⟨mF.thirdKindReciprocity_of_genus _, mF.secondKindReciprocity_of_genus _⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2Analytic
