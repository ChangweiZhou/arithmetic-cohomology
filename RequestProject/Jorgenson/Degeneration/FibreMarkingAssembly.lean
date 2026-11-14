module

public import RequestProject.Jorgenson.Degeneration.FibreMarkingPeriods
public import RequestProject.Jorgenson.Degeneration.FibreMarkingCoreLoop
public import RequestProject.Jorgenson.Degeneration.FibreMarkingExterior
public import RequestProject.Jorgenson.Degeneration.ThetaCharDegenerationFibre

/-!
# The fibre markings of `ThetaCharDegenerationFibre`

For the `n`-th plumbing fibre the marking is

* `A_a = pushLoop (aE a)`, `B_a = pushLoop (bE a)` (`a : ι`): base loops `aE a, bE a` of the
  exterior atlas, pushed into the fibre exterior;
* `A_{g+1} = coreLoop` (the neck core circle, *literally* Codex's `coreChartChain`);
* `B_{g+1} = bNew`: an embedded C¹ loop with Codex's crossing-cycle periods (the smoothing of
  Codex's `CrossingArc.chartChain` at its two junctions).

`FibreMarkingInput` collects what is **not** on the branch, as precise hypotheses:
* `base_a`, `base_b`: the base marking `m` consists of the (forgotten) exterior loops;
* `fay_a`, `fay_b`: Codex's old cycles `N.oldA`, `P.oldB` are these same exterior loops (this
  fixes Codex's chains consistently with the marking);
* `crossing_periods`: `bNew` has the periods of Codex's crossing B-chain `N.bCycles … (.inr ())`
  on Codex's forms (homotopy/Cauchy invariance of the smoothing is not on the branch);
* `holo_alt`, `inner_eq`, `generates`: the analytic conditions (α), (β), (γ) of
  `SymplecticMarking` for these loops on the fibre (Riemann bilinear relations and generation
  of `H₁` of the plumbed surface — not on the branch).

From these, *proved here*:
* `fibreMarking` : the `SymplecticMarking` of the fibre atlas;
* `hΩF` (`FibreMarkingInput.eventually_bPeriodMatrix_eq`), using `N.a_periods` and the
  uniqueness of the normalised period matrix;
* the characteristic `fibreChar n` of `plumbingSpinAtlas` w.r.t. `fibreMarking` (so `hεF` is
  `rfl`), with `hεFnode` (NS along the core: `coreLoop_spinQuadraticOf_one`) and `hεFbase`
  (`pushLoop_spinQuadratic`: the plumbed spin structure is `Q` on the exterior);
* `eventually_fibreSpinNoHarmonic_of_fibreMarking`,
  `theorem312Compact_of_flatConvexCapDoubleDifference_fibreMarking`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ComplexConjugate ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FibreMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
  ArithCoh.Jorgenson.Gluing

section Loops

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

/-- The fibre A-loops: pushed exterior loops and the core circle. -/
def fibreA (aE : ι → ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)) :
    ι ⊕ Unit → ArithCoh.Theta.EmbeddedLoop (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) :=
  Sum.elim (fun a => pushLoop B τ S hcharts hfirst hsecond (aE a))
    (fun _ => coreLoop B τ S hcharts hfirst hsecond)

/-- The fibre B-loops: pushed exterior loops and the new B-loop. -/
def fibreB (bE : ι → ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty))
    (bNew : ArithCoh.Theta.EmbeddedLoop (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)) :
    ι ⊕ Unit → ArithCoh.Theta.EmbeddedLoop (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) :=
  Sum.elim (fun a => pushLoop B τ S hcharts hfirst hsecond (bE a)) (fun _ => bNew)

/-- Equal chains (up to the length cast) give equal pushed periods. -/
theorem exteriorChartChain_integral_cast {n m : ℕ} (h : n = m)
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (C' : ChartChain (openAtlas S B.exterior B.exterior_nonempty) m) (hc : h ▸ C = C')
    (w : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ) :
    (exteriorChartChain τ hcharts hfirst hsecond C).integral w =
      (exteriorChartChain τ hcharts hfirst hsecond C').integral w := by
  subst h
  subst hc
  rfl

end Loops

section Input

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
variable (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **The inputs for the `n`-th fibre marking that are not on the branch.** -/
structure FibreMarkingInput (n : ℕ) where
  /-- Base A-loops staying in the exterior. -/
  aE : ι → ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)
  /-- Base B-loops staying in the exterior. -/
  bE : ι → ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)
  /-- The new B-loop (smoothed crossing cycle). -/
  bNew : ArithCoh.Theta.EmbeddedLoop
    (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
  base_a : ∀ i, m.a i = toBaseLoop S B.exterior B.exterior_nonempty (aE i)
  base_b : ∀ i, m.b i = toBaseLoop S B.exterior B.exterior_nonempty (bE i)
  fay_a : ∀ a, ∃ h : (aE a).len = N.oldSegments a, h ▸ (aE a).chain = N.oldA a
  fay_b : ∀ i, ∃ h : (bE i).len = D.oldSegments i, h ▸ (bE i).chain = D.oldB i
  crossing_periods : ∀ j, bNew.chain.integral
      (N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j) =
    (N.bCycles D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n (Sum.inr ())).integral
      (N.form hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n j)
  holo_alt : ∀ f g : ArithCoh.Theta.holForms
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)),
    ∑ i, (ArithCoh.Theta.chainIntegral _
          (fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) aE i).toChartLoop f *
        ArithCoh.Theta.chainIntegral _
          (fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) bE bNew i).toChartLoop g -
      ArithCoh.Theta.chainIntegral _
          (fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) bE bNew i).toChartLoop f *
        ArithCoh.Theta.chainIntegral _
          (fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) aE i).toChartLoop g) = 0
  inner_eq : ∀ (Pt : ArithCoh.Theta.ChartPartition
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)))
      (f g : ArithCoh.Theta.holForms
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))),
    ArithCoh.Theta.formInner _ Pt f g = (Complex.I / 2) *
      ∑ i, (ArithCoh.Theta.chainIntegral _
          (fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) aE i).toChartLoop f *
        conj (ArithCoh.Theta.chainIntegral _
          (fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) bE bNew i).toChartLoop g) -
      ArithCoh.Theta.chainIntegral _
          (fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) bE bNew i).toChartLoop f *
        conj (ArithCoh.Theta.chainIntegral _
          (fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) aE i).toChartLoop g))
  generates : ∀ γ : ArithCoh.Theta.ChartLoop
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)),
    ∃ p q : ι ⊕ Unit → ℤ, ∀ f, ArithCoh.Theta.chainIntegral _ γ f = ∑ i,
      ((p i : ℂ) * ArithCoh.Theta.chainIntegral _
          (fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) aE i).toChartLoop f +
        (q i : ℂ) * ArithCoh.Theta.chainIntegral _
          (fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) bE bNew i).toChartLoop f)

variable {hcharts he₁ he₂ N D m}

namespace FibreMarkingInput

variable {n : ℕ} (I : FibreMarkingInput hcharts he₁ he₂ N D m n)

/-- **The fibre marking** `(A_a, B_a)_{a : ι} ⊕ (core circle, new B-loop)`. -/
def marking : ArithCoh.Theta.SymplecticMarking
    (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (ι ⊕ Unit) where
  a := fibreA B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) I.aE
  b := fibreB B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) I.bE I.bNew
  holo_alt := I.holo_alt
  inner_eq := I.inner_eq
  generates := I.generates

theorem marking_a_inl (a : ι) : I.marking.a (Sum.inl a) =
    pushLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (I.aE a) := rfl

theorem marking_a_inr : I.marking.a (Sum.inr ()) =
    coreLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) := rfl

theorem marking_b_inl (a : ι) : I.marking.b (Sum.inl a) =
    pushLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (I.bE a) := rfl

theorem marking_b_inr : I.marking.b (Sum.inr ()) = I.bNew := rfl

/-- The marking has Codex's A-periods. -/
theorem hasFayAPeriods :
    HasFayAPeriods N hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n I.marking := by
  intro a j
  cases a with
  | inl a =>
    obtain ⟨h, hc⟩ := I.fay_a a
    exact exteriorChartChain_integral_cast B (N.parameter n) S hcharts _ _ h _ _ hc _
  | inr u => cases u; rfl

/-- The marking has Codex's B-periods. -/
theorem hasFayBPeriods :
    HasFayBPeriods N D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n I.marking := by
  intro i j
  cases i with
  | inl i =>
    obtain ⟨h, hc⟩ := I.fay_b i
    exact exteriorChartChain_integral_cast B (N.parameter n) S hcharts _ _ h _ _ hc _
  | inr u => cases u; exact I.crossing_periods j

/-- **`hΩF` for one fibre.** -/
theorem bPeriodMatrix_eq :
    N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n =
      ArithCoh.Theta.periodMatrix _ I.marking :=
  (periodMatrix_eq_bPeriodMatrix N D hcharts _ _ n I.marking I.hasFayAPeriods
    I.hasFayBPeriods).symm

variable (Q : SpinAtlas S)

/-- The spin characteristic of Codex's plumbed spin structure w.r.t. the fibre marking. -/
def char : ArithCoh.Theta.HalfChar (ι ⊕ Unit) :=
  (fun i => ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (I.marking.a i).toImmersedLoop,
    fun i => ArithCoh.Theta.spinQuadratic _
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (I.marking.b i).toImmersedLoop)

/-- `hεF`: `char` *is* the spin characteristic. -/
theorem isSpinCharacteristic_char :
    ArithCoh.Theta.IsSpinCharacteristic _ I.marking
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (I.char Q) := rfl

/-- `hεFnode`: **NS along the vanishing cycle.** -/
theorem char_node [PreconnectedSpace X] : (I.char Q).1 (Sum.inr ()) = 0 := by
  change ArithCoh.Theta.spinQuadratic _ _ _
    (coreLoop B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)).toImmersedLoop = 0
  rw [spinQuadratic_spinCocycle_eq_one]
  exact coreLoop_spinQuadraticOf_one B (N.parameter n) S hcharts _ _ _

/-- `hεFbase`: on the old cycles the characteristic is the base one. -/
theorem restrictChar_char [PreconnectedSpace X] (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀) :
    ArithCoh.Jorgenson.Theta.restrictChar (I.char Q) = ε₀ := by
  rw [hε]
  unfold ArithCoh.Jorgenson.Theta.restrictChar
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · change ArithCoh.Theta.spinQuadratic _ _ _ (pushLoop B (N.parameter n) S hcharts
      (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (I.aE a)).toImmersedLoop = _
    rw [pushLoop_spinQuadratic]
    exact congrArg (fun γ => ArithCoh.Theta.spinQuadratic S (spinCocycle Q)
      (spinData_spinCocycle Q) (ArithCoh.Theta.EmbeddedLoop.toImmersedLoop γ)) (I.base_a a).symm
  · change ArithCoh.Theta.spinQuadratic _ _ _ (pushLoop B (N.parameter n) S hcharts
      (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (I.bE a)).toImmersedLoop = _
    rw [pushLoop_spinQuadratic]
    exact congrArg (fun γ => ArithCoh.Theta.spinQuadratic S (spinCocycle Q)
      (spinData_spinCocycle Q) (ArithCoh.Theta.EmbeddedLoop.toImmersedLoop γ)) (I.base_b a).symm

end FibreMarkingInput

end Input

/-! ### Plugging into `ThetaCharDegenerationFibre` -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X] [PreconnectedSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Q : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
  {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
  (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **`FibreSpinNoHarmonic` eventually, from the fibre-marking inputs.** All marking hypotheses
of `eventually_fibreSpinNoHarmonic_char` (`mF`, `hΩF`, `εF`, `hεF`, `hεFnode`, `hεFbase`) are
discharged by `FibreMarkingInput`; the fibre Riemann vanishing `hVF` remains. -/
theorem eventually_fibreSpinNoHarmonic_of_fibreMarking
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (I : ∀ n, FibreMarkingInput hcharts he₁ he₂ N D m n)
    (hVF : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (I n).marking
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))) :
    ∀ᶠ n in atTop, FibreSpinNoHarmonic B (N.parameter n) S hcharts A Q e₁ e₂ he₁ he₂ :=
  ThetaCharDegenerationFibre.eventually_fibreSpinNoHarmonic_char B S hcharts A Q e₁ e₂ he₁ he₂
    N D m hm hΩ hV ε₀ hε hbase (fun n => (I n).marking)
    (Eventually.of_forall fun n => (I n).bPeriodMatrix_eq) hVF (fun n => (I n).char Q)
    (Eventually.of_forall fun n => (I n).isSpinCharacteristic_char Q)
    (Eventually.of_forall fun n => (I n).char_node Q)
    (Eventually.of_forall fun n => (I n).restrictChar_char Q ε₀ hε)

end Fibre

section Gate

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁] [PreconnectedSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀] [PreconnectedSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀))) (τ : ℕ → Parameter)
  (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (N₁ : NormalizedSeedCollection (ι := ι₁) B₁ S₁ e₁₁ e₂₁)
  {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1} (D₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) B₀ S₀ e₁₀ e₂₀)
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1} (D₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)
  (m₁ : ArithCoh.Theta.SymplecticMarking S₁ ι₁) (m₀ : ArithCoh.Theta.SymplecticMarking S₀ ι₀)

/-- **The C4 gate from the fibre-marking inputs.** -/
theorem theorem312Compact_of_flatConvexCapDoubleDifference_fibreMarking
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀)
    (Lcap : ℕ → ℝ)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = τ n) (hτ₀ : ∀ n, N₀.parameter (n + k₀) = τ n)
    (hm₁ : ArithCoh.Theta.GenusEqMarkingCard S₁ m₁)
    (hm₀ : ArithCoh.Theta.GenusEqMarkingCard S₀ m₀)
    (hΩ₁ : D₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S₁ m₁)
    (hΩ₀ : D₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S₀ m₀)
    (hV₁ : ArithCoh.Theta.SpinThetaVanishing S₁ m₁ (spinCocycle P₁) (spinData_spinCocycle P₁))
    (hV₀ : ArithCoh.Theta.SpinThetaVanishing S₀ m₀ (spinCocycle P₀) (spinData_spinCocycle P₀))
    (ε₁ : ArithCoh.Theta.HalfChar ι₁) (ε₀ : ArithCoh.Theta.HalfChar ι₀)
    (hε₁ : ArithCoh.Theta.IsSpinCharacteristic S₁ m₁ (spinCocycle P₁) (spinData_spinCocycle P₁)
      ε₁)
    (hε₀ : ArithCoh.Theta.IsSpinCharacteristic S₀ m₀ (spinCocycle P₀) (spinData_spinCocycle P₀)
      ε₀)
    (I₁ : ∀ n, FibreMarkingInput hcharts₁ he₁₁ he₂₁ N₁ D₁ m₁ n)
    (I₀ : ∀ n, FibreMarkingInput hcharts₀ he₁₀ he₂₀ N₀ D₀ m₀ n)
    (hVF₁ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (I₁ n).marking
      (spinCocycle (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)))
    (hVF₀ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (I₀ n).marking
      (spinCocycle (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)))
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ :=
  ThetaCharDegenerationFibre.theorem312Compact_of_flatConvexCapDoubleDifference_thetaChar
    B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁ P₀ e₁₀ e₂₀ he₁₀ he₂₀
    N₁ D₁ k₁ N₀ D₀ k₀ m₁ m₀ hm Lcap hτ₁ hτ₀ hm₁ hm₀ hΩ₁ hΩ₀ hV₁ hV₀ ε₁ ε₀ hε₁ hε₀
    (fun n => (I₁ n).marking) (fun n => (I₀ n).marking)
    (Eventually.of_forall fun n => (I₁ n).bPeriodMatrix_eq)
    (Eventually.of_forall fun n => (I₀ n).bPeriodMatrix_eq) hVF₁ hVF₀
    (fun n => (I₁ n).char P₁) (fun n => (I₀ n).char P₀)
    (Eventually.of_forall fun n => (I₁ n).isSpinCharacteristic_char P₁)
    (Eventually.of_forall fun n => (I₀ n).isSpinCharacteristic_char P₀)
    (Eventually.of_forall fun n => (I₁ n).char_node P₁)
    (Eventually.of_forall fun n => (I₀ n).char_node P₀)
    (Eventually.of_forall fun n => (I₁ n).restrictChar_char P₁ ε₁ hε₁)
    (Eventually.of_forall fun n => (I₀ n).restrictChar_char P₀ ε₀ hε₀)
    hbase₁ hbase₀ hdd

end Gate

end ArithCoh.Jorgenson.Degeneration.FibreMarking
