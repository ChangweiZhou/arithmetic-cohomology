module

public import RequestProject.Jorgenson.Degeneration.FibreSpinNoHarmonicTheta
public import RequestProject.Jorgenson.Degeneration.ThetaCharDegeneration

/-!
# `FibreSpinNoHarmonic` from θ with a general fibre spin characteristic

`FibreSpinNoHarmonicTheta` assumed the base and fibre spin characteristics are `0`. Here:

* base characteristic `ε₀ : HalfChar ι` arbitrary (w.r.t. the base marking `m`);
* fibre characteristic `εF n : HalfChar (ι ⊕ Unit)` (w.r.t. the fibre marking `mF n`), allowed to
  depend on `n`, with eventually
  - node A-component `(εF n).1 (.inr ()) = 0` (NS along the vanishing cycle `A_{g+1}`), and
  - `restrictChar (εF n) = ε₀` (the old A/B-components are the base ones);
  the node B-component `(εF n).2 (.inr ())` (the sign along the new cycle `B_{g+1}`, the free
  plumbing datum `tateDelta`) is **arbitrary** and may even change with `n`.

The node A-component `1` (Ramond along `A_{g+1}`) is excluded; for it θ[εF](0,Ω_n) → 0
(`OneNodePeriods.halfChar_theta_tendsto_zero`), so θ gives no information.

* `eventually_fibreHalfCharTheta_ne_zero`, `eventually_fibreSpinNoHarmonic_char`,
  `eventually_fibreSpinNoHarmonic_char_shift`,
  `theorem312Compact_of_flatConvexCapDoubleDifference_thetaChar`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.ThetaCharDegenerationFibre

open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Gluing

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Q : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
  {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
  (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **Steps 1–2 with characteristics.** Base h⁰(S) = 0, base `SpinThetaVanishing`, base spin
characteristic `ε₀` give eventually `θ[ε](0, Ω_n) ≠ 0` on the actual fibre period matrices, for
*every* `ε` with node A-component `0` and restriction `ε₀`. -/
theorem eventually_fibreHalfCharTheta_ne_zero
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q) :
    ∀ᶠ n in atTop, ∀ ε : ArithCoh.Theta.HalfChar (ι ⊕ Unit), ε.1 (.inr ()) = 0 →
      ArithCoh.Jorgenson.Theta.restrictChar ε = ε₀ →
      ε.theta (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n) 0 ≠ 0 := by
  have h0 : (spinCocycle Q).h0 = 0 := (baseSpinNoHarmonic_iff_h0_eq_zero S hcharts A Q).mp hbase
  have hθ0 : ε₀.theta D.oldPeriodMatrix 0 ≠ 0 := by
    have := (hV ε₀ hε).mp h0
    rwa [← hΩ] at this
  exact ArithCoh.Jorgenson.Theta.OneNodePeriods.eventually_halfChar_theta_ne_zero
    (P := N.oneNodePeriods D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (hpos_of_genusEqMarkingCard S m hm hΩ) ε₀ hθ0

/-- **`FibreSpinNoHarmonic` eventually, general characteristics.** As
`FibreSpinNoHarmonicTheta.eventually_fibreSpinNoHarmonic`, but with base characteristic `ε₀`
and fibre characteristic `εF n` of the shape `(ε₀, node A-part 0, node B-part arbitrary)`. -/
theorem eventually_fibreSpinNoHarmonic_char
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (mF : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁)
        (he₂ ▸ hcharts e₂)) (ι ⊕ Unit))
    (hΩF : ∀ᶠ n in atTop, N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n =
      ArithCoh.Theta.periodMatrix _ (mF n))
    (hVF : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)))
    (εF : ℕ → ArithCoh.Theta.HalfChar (ι ⊕ Unit))
    (hεF : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (εF n))
    (hεFnode : ∀ᶠ n in atTop, (εF n).1 (.inr ()) = 0)
    (hεFbase : ∀ᶠ n in atTop, ArithCoh.Jorgenson.Theta.restrictChar (εF n) = ε₀) :
    ∀ᶠ n in atTop, FibreSpinNoHarmonic B (N.parameter n) S hcharts A Q e₁ e₂ he₁ he₂ := by
  filter_upwards [eventually_fibreHalfCharTheta_ne_zero B S hcharts A Q e₁ e₂ he₁ he₂ N D m hm
    hΩ hV ε₀ hε hbase, hΩF, hVF, hεF, hεFnode, hεFbase] with n hθ hΩn hVn hεn hnode hres
  have hθ' : (εF n).theta (ArithCoh.Theta.periodMatrix _ (mF n)) 0 ≠ 0 := by
    rw [← hΩn]
    exact hθ (εF n) hnode hres
  have h0 := (hVn (εF n) hεn).mpr hθ'
  unfold FibreSpinNoHarmonic
  exact (isEmpty_zeroIndex_iff_h0_eq_zero _ _ _ _).mpr h0

/-- **Reindexed form** along `τ n = N.parameter (n + k)`; the fibre characteristic is indexed
like `mF`, i.e. by the Fay index `n + k`. -/
theorem eventually_fibreSpinNoHarmonic_char_shift (τ : ℕ → Parameter) (k : ℕ)
    (hτ : ∀ n, N.parameter (n + k) = τ n)
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (mF : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B (N.parameter n) S hcharts (he₁ ▸ hcharts e₁)
        (he₂ ▸ hcharts e₂)) (ι ⊕ Unit))
    (hΩF : ∀ᶠ n in atTop, N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) n =
      ArithCoh.Theta.periodMatrix _ (mF n))
    (hVF : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts)))
    (εF : ℕ → ArithCoh.Theta.HalfChar (ι ⊕ Unit))
    (hεF : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF n)
      (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
      (εF n))
    (hεFnode : ∀ᶠ n in atTop, (εF n).1 (.inr ()) = 0)
    (hεFbase : ∀ᶠ n in atTop, ArithCoh.Jorgenson.Theta.restrictChar (εF n) = ε₀) :
    ∀ᶠ n in atTop, FibreSpinNoHarmonic B (τ n) S hcharts A Q e₁ e₂ he₁ he₂ := by
  have h := (tendsto_add_atTop_nat k).eventually
    (eventually_fibreSpinNoHarmonic_char B S hcharts A Q e₁ e₂ he₁ he₂ N D m hm hΩ hV ε₀ hε
      hbase mF hΩF hVF εF hεF hεFnode hεFbase)
  filter_upwards [h] with n hn
  rw [← hτ n]
  exact hn

end Fibre

/-! ### The C4 gate with general characteristics -/

section Gate

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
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

/-- **The C4 gate with general spin characteristics.** As
`FibreSpinNoHarmonicTheta.theorem312Compact_of_flatConvexCapDoubleDifference_theta`, with base
characteristics `ε₁, ε₀` and fibre characteristics `εF₁ n, εF₀ n` of shape
`(ε_a, node A-part 0, node B-part arbitrary)`. -/
theorem theorem312Compact_of_flatConvexCapDoubleDifference_thetaChar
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
    (mF₁ : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B₁ (N₁.parameter n) S₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁)
        (he₂₁ ▸ hcharts₁ e₂₁)) (ι₁ ⊕ Unit))
    (mF₀ : ∀ n, ArithCoh.Theta.SymplecticMarking
      (plumbingDifferentialAtlas B₀ (N₀.parameter n) S₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀)
        (he₂₀ ▸ hcharts₀ e₂₀)) (ι₀ ⊕ Unit))
    (hΩF₁ : ∀ᶠ n in atTop,
      N₁.bPeriodMatrix D₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) n =
        ArithCoh.Theta.periodMatrix _ (mF₁ n))
    (hΩF₀ : ∀ᶠ n in atTop,
      N₀.bPeriodMatrix D₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) n =
        ArithCoh.Theta.periodMatrix _ (mF₀ n))
    (hVF₁ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF₁ n)
      (spinCocycle (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)))
    (hVF₀ : ∀ᶠ n in atTop, ArithCoh.Theta.SpinThetaVanishing _ (mF₀ n)
      (spinCocycle (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)))
    (εF₁ : ℕ → ArithCoh.Theta.HalfChar (ι₁ ⊕ Unit))
    (εF₀ : ℕ → ArithCoh.Theta.HalfChar (ι₀ ⊕ Unit))
    (hεF₁ : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF₁ n)
      (spinCocycle (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₁ (N₁.parameter n) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)) (εF₁ n))
    (hεF₀ : ∀ᶠ n in atTop, ArithCoh.Theta.IsSpinCharacteristic _ (mF₀ n)
      (spinCocycle (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
      (spinData_spinCocycle
        (plumbingSpinAtlas B₀ (N₀.parameter n) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)) (εF₀ n))
    (hεFnode₁ : ∀ᶠ n in atTop, (εF₁ n).1 (.inr ()) = 0)
    (hεFnode₀ : ∀ᶠ n in atTop, (εF₀ n).1 (.inr ()) = 0)
    (hεFbase₁ : ∀ᶠ n in atTop, ArithCoh.Jorgenson.Theta.restrictChar (εF₁ n) = ε₁)
    (hεFbase₀ : ∀ᶠ n in atTop, ArithCoh.Jorgenson.Theta.restrictChar (εF₀ n) = ε₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ :=
  theorem312Compact_of_flatConvexCapDoubleDifference B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ
    P₁ e₁₁ e₂₁ he₁₁ he₂₁ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hm Lcap
    (eventually_fibreSpinNoHarmonic_char_shift B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ N₁ D₁ m₁
      τ k₁ hτ₁ hm₁ hΩ₁ hV₁ ε₁ hε₁ hbase₁ mF₁ hΩF₁ hVF₁ εF₁ hεF₁ hεFnode₁ hεFbase₁)
    (eventually_fibreSpinNoHarmonic_char_shift B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ N₀ D₀ m₀
      τ k₀ hτ₀ hm₀ hΩ₀ hV₀ ε₀ hε₀ hbase₀ mF₀ hΩF₀ hVF₀ εF₀ hεF₀ hεFnode₀ hεFbase₀)
    hbase₁ hbase₀ hdd

end Gate

end ArithCoh.Jorgenson.Degeneration.ThetaCharDegenerationFibre
