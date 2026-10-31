module

public import RequestProject.Jorgenson.Gluing.GateMatchedCap

/-!
# The matched capped base and its C3/C4 gates (T5 repair, part 2)

The capped-base construction of `GateCleanupConvexCapGate` redone with the **matched** convex
cap `matchedCappedDensity` (`DirichletCancelMetric`; same convex cap on `|z| ≤ ¼`, glued in with
the fibre's own cutoff `endCutoff (log |z|)`):

* `matchedCappedBaseWeight`, `matchedCappedBaseWeightScalar` (chart readings, support),
  `matchedCappedBaseMetric` (an `AtlasMetric`: positivity, smoothness and the conformal transition
  law are its fields `positive`, `smooth`, `transform`, restated as
  `matchedCappedBaseMetric_pos/_smooth/_transform`), and its weight on the marked unit disks:
  `matchedCappedBaseMetric_weight_first/_second` (`= matchedCappedDensity` of the background) —
  hence exactly the convex cap `capProfile'` on `|z| ≤ ¼` (`…_inner`) and the background on
  `|z| ≥ ½` (`…_outer`).
* `matchedCappedBaseSpinLogDet`, `matchedCappedBaseStructureConst`,
  `MatchedCappedBaseSpinNoHarmonic` (from the base: `matchedCappedBaseSpinNoHarmonic_of_base`).
* Polyakov to the matched cap (`matchedCappedBase_sub_base`, `…_scalar`), matched pairs
  (`matchedCappedBaseWeight_chart_eq_of_matched`, `baseLocalMatched_eq_of_matched`).
* Gates `theorem312Compact_of_flatMatchedCapDoubleDifference` (h⁰ inputs: bases and grafted
  fibres only) and `theorem311Compact_of_flatMatchedCapDoubleDifference`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.DirichletCancel
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **The matched capped base weight on the spin charts** (cap radius `capRadius L`). -/
def matchedCappedBaseWeight (L : ℝ) : ComplexFibreSmoothWeight (PaperJ.surfaceScalarAtlas S) :=
  twoMatchedCapWeight _ e₁ e₂ (A.weight ⟨S.chart e₁, hcharts e₁⟩)
    (A.weight ⟨S.chart e₂, hcharts e₂⟩)
    (capRadius L) (capRadius_pos L)
    (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (marked_first_disk B S e₁ he₁) (marked_second_disk B S e₂ he₂)

theorem matchedCappedBaseWeight_chart_first (L : ℝ) :
    (matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ =
      matchedCapChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) :=
  twoMatchedCapWeight_chart_first _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem matchedCappedBaseWeight_chart_second (L : ℝ) :
    (matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ =
      matchedCapChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) :=
  twoMatchedCapWeight_chart_second _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem matchedCappedBaseWeight_tsupport_subset (L : ℝ) :
    tsupport (matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).fn ⊆
      (S.chart e₁).source ∪ (S.chart e₂).source :=
  twoMatchedCapWeight_tsupport_subset _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The same matched capped weight on the scalar charts of the base (for C3). -/
def matchedCappedBaseWeightScalar (L : ℝ) :
    ComplexFibreSmoothWeight (CitedInputs.baseLineAtlas S hcharts A) :=
  twoMatchedCapWeight _ e₁ e₂ (A.weight ⟨S.chart e₁, hcharts e₁⟩)
    (A.weight ⟨S.chart e₂, hcharts e₂⟩)
    (capRadius L) (capRadius_pos L)
    (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (marked_first_disk B S e₁ he₁) (marked_second_disk B S e₂ he₂)

theorem matchedCappedBaseWeightScalar_chart_first (L : ℝ) :
    (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ =
      matchedCapChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) :=
  twoMatchedCapWeight_chart_first _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem matchedCappedBaseWeightScalar_chart_second (L : ℝ) :
    (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ =
      matchedCapChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) :=
  twoMatchedCapWeight_chart_second _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem matchedCappedBaseWeightScalar_tsupport_subset (L : ℝ) :
    tsupport (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).fn ⊆
      (S.chart e₁).source ∪ (S.chart e₂).source :=
  twoMatchedCapWeight_tsupport_subset _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **c of the matched capped base** (scalar structure constant). -/
def matchedCappedBaseStructureConst (L : ℝ) : ℝ :=
  Lemma62Surface.structureConst (CitedInputs.baseLineAtlas S hcharts A)
    (CitedInputs.basePartition S hcharts A)
    ((matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).conformalArea
      (CitedInputs.baseArea S hcharts A) 1)
    (CitedInputs.baseUnitMetric S hcharts A)

/-- The matched capped metric `e^Φ A` on the base charts. -/
abbrev matchedCappedBaseMetric (L : ℝ) : AtlasMetric S.chart :=
  PaperJ.conformalAtlasMetric S (CitedInputs.baseAtlasMetric S hcharts A)
    (matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L)

theorem matchedCappedBaseMetric_weight (L : ℝ) (i : S.ι) (z : ℂ) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight i z =
      Real.exp ((matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L).chart i z) *
        A.weight ⟨S.chart i, hcharts i⟩ z := by
  rw [PaperJ.conformalAtlasMetric_weight, one_mul, CitedInputs.baseAtlasMetric_weight]

/-- **Positivity** of the matched capped metric. -/
theorem matchedCappedBaseMetric_pos (L : ℝ) (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    0 < (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight i z :=
  (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).positive i z hz

/-- **Smoothness** of the matched capped metric. -/
theorem matchedCappedBaseMetric_smooth (L : ℝ) (i : S.ι) :
    ContDiffOn ℝ ∞ ((matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight i)
      (S.chart i).target :=
  (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).smooth i

/-- **The conformal transition law** of the matched capped metric. -/
theorem matchedCappedBaseMetric_transform (L : ℝ) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight i z =
      Complex.normSq (deriv (transition S.chart i j) z) *
        (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight j
          (transition S.chart i j z) :=
  (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).transform i j z hz

/-- **The matched capped metric on the first marked disk** is `matchedCappedDensity`. -/
theorem matchedCappedBaseMetric_weight_first (L : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z =
      matchedCappedDensity (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) z := by
  rw [matchedCappedBaseMetric_weight, matchedCappedBaseWeight_chart_first]
  exact exp_matchedCapChartFn_mul _ (capRadius_pos L) hz
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁) z hz)

/-- **The matched capped metric on the second marked disk** is `matchedCappedDensity`. -/
theorem matchedCappedBaseMetric_weight_second (L : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z =
      matchedCappedDensity (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) z := by
  rw [matchedCappedBaseMetric_weight, matchedCappedBaseWeight_chart_second]
  exact exp_matchedCapChartFn_mul _ (capRadius_pos L) hz
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂) z hz)

/-- On `|z| ≤ ¼` of the first marked disk the matched capped metric is the convex cap. -/
theorem matchedCappedBaseMetric_weight_first_inner (L : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z =
      capProfile' (capRadius L) z := by
  rw [matchedCappedBaseMetric_weight_first B S hcharts A e₁ e₂ he₁ he₂ L
    (by simp only [Metric.mem_ball, dist_zero_right]; linarith),
    matchedCappedDensity_inner _ _ hz]

theorem matchedCappedBaseMetric_weight_second_inner (L : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z =
      capProfile' (capRadius L) z := by
  rw [matchedCappedBaseMetric_weight_second B S hcharts A e₁ e₂ he₁ he₂ L
    (by simp only [Metric.mem_ball, dist_zero_right]; linarith),
    matchedCappedDensity_inner _ _ hz]

/-- On `½ ≤ |z| < 1` of the first marked disk the matched capped metric is the background. -/
theorem matchedCappedBaseMetric_weight_first_outer (L : ℝ) {z : ℂ}
    (hz : (1 / 2 : ℝ) ≤ ‖z‖) (hz1 : ‖z‖ < 1) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z =
      A.weight ⟨S.chart e₁, hcharts e₁⟩ z := by
  rw [matchedCappedBaseMetric_weight_first B S hcharts A e₁ e₂ he₁ he₂ L
    (by simpa using hz1), matchedCappedDensity_outer _ _ hz]

theorem matchedCappedBaseMetric_weight_second_outer (L : ℝ) {z : ℂ}
    (hz : (1 / 2 : ℝ) ≤ ‖z‖) (hz1 : ‖z‖ < 1) :
    (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z =
      A.weight ⟨S.chart e₂, hcharts e₂⟩ z := by
  rw [matchedCappedBaseMetric_weight_second B S hcharts A e₁ e₂ he₁ he₂ L
    (by simpa using hz1), matchedCappedDensity_outer _ _ hz]

variable (P : SpinAtlas S)

/-- **log det Δ_S of the matched capped base** (neck length `L`). -/
def matchedCappedBaseSpinLogDet (L : ℝ) : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas P) (spinAnalyticPartition P)
    (spinAnalyticArea P (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L))
    (spinAnalyticMetric P (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L)))

/-- h⁰(S) = 0 on the matched capped base (spectral form). -/
def MatchedCappedBaseSpinNoHarmonic (L : ℝ) : Prop :=
  IsEmpty (HeatZetaBridge.ZeroIndex
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas P)
      (spinAnalyticPartition P)
      (spinAnalyticArea P (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L))
      (spinAnalyticMetric P (matchedCappedBaseMetric B S hcharts A e₁ e₂ he₁ he₂ L))))

/-- Matched capped h⁰ from base h⁰ (`zeroModeCard_metric_indep`). -/
theorem matchedCappedBaseSpinNoHarmonic_of_base
    (h0 : CitedInputs.BaseSpinNoHarmonic S hcharts A P) (L : ℝ) :
    MatchedCappedBaseSpinNoHarmonic B S hcharts A e₁ e₂ he₁ he₂ P L :=
  isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h0

/-- h⁰ on the matched capped base agrees with h⁰ on the old convex-capped base. -/
theorem matchedCappedBaseSpinNoHarmonic_iff (L : ℝ) :
    MatchedCappedBaseSpinNoHarmonic B S hcharts A e₁ e₂ he₁ he₂ P L ↔
      CappedBaseSpinNoHarmonic' B S hcharts A e₁ e₂ he₁ he₂ P L :=
  ⟨fun h => isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h,
    fun h => isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h⟩

/-- **Base Polyakov to the matched cap** (spin). -/
theorem matchedCappedBase_sub_base (L : ℝ) (h0 : CitedInputs.BaseSpinNoHarmonic S hcharts A P) :
    matchedCappedBaseSpinLogDet B S hcharts A e₁ e₂ he₁ he₂ P L -
        CitedInputs.baseSpinLogDet S hcharts A P =
      (chartSpinLocal (matchedCapChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) +
        chartSpinLocal (matchedCapChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
          (A.weight ⟨S.chart e₂, hcharts e₂⟩)) / (24 * Real.pi) := by
  have h0₁ := matchedCappedBaseSpinNoHarmonic_of_base B S hcharts A e₁ e₂ he₁ he₂ P h0 L
  have h := surfaceSpinLogDet_conformal_chart_two S P (CitedInputs.baseAtlasMetric S hcharts A)
    (matchedCappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L) (@Nat.card_of_isEmpty _ h0)
    (@Nat.card_of_isEmpty _ h0₁) (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂)
    (matchedCappedBaseWeight_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)
  rw [matchedCappedBaseWeight_chart_first, matchedCappedBaseWeight_chart_second] at h
  exact h

/-- **Base Polyakov to the matched cap** (scalar structure constant; connected base). -/
theorem matchedCappedBase_sub_base_scalar [ConnectedSpace X] (L : ℝ) :
    matchedCappedBaseStructureConst B S hcharts A e₁ e₂ he₁ he₂ L -
        CitedInputs.baseStructureConst S hcharts A =
      -((chartSpinLocal (matchedCapChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) +
        chartSpinLocal (matchedCapChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
          (A.weight ⟨S.chart e₂, hcharts e₂⟩)) / (12 * Real.pi)) := by
  have hsc : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
    unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _
  have h := structureConst_conformal_chart_two hsc (inferInstance : ConnectedSpace X)
    (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)
    (CitedInputs.baseUnitMetric S hcharts A) (fun _ _ => rfl)
    (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L) (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂)
    (matchedCappedBaseWeightScalar_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)
  rw [matchedCappedBaseWeightScalar_chart_first, matchedCappedBaseWeightScalar_chart_second] at h
  exact h

end Base

/-! ### Matched pairs and gates -/

section Gates

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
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

/-- **Matched pairs, matched capped weights in the marked charts.** -/
theorem matchedCappedBaseWeight_chart_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) (L : ℝ) :
    (matchedCappedBaseWeight B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L).chart e₁₁ =
        (matchedCappedBaseWeight B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L).chart e₁₀ ∧
      (matchedCappedBaseWeight B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L).chart e₂₁ =
        (matchedCappedBaseWeight B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L).chart e₂₀ := by
  have h := baseMarked_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
    e₁₀ e₂₀ he₁₀ he₂₀ hm
  rw [matchedCappedBaseWeight_chart_first, matchedCappedBaseWeight_chart_first,
    matchedCappedBaseWeight_chart_second, matchedCappedBaseWeight_chart_second]
  exact ⟨matchedCapChartFn_congr _ fun z hz => h.1 z (Metric.ball_subset_closedBall hz),
    matchedCapChartFn_congr _ fun z hz => h.2 z (Metric.ball_subset_closedBall hz)⟩

/-- **The matched-cap base local terms of a matched pair agree**, for every cap radius. -/
theorem baseLocalMatched_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) (δ : ℝ) :
    chartSpinLocal (matchedCapChartFn (A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩) δ)
          (A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩) +
        chartSpinLocal (matchedCapChartFn (A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩) δ)
          (A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩) =
      chartSpinLocal (matchedCapChartFn (A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩) δ)
          (A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩) +
        chartSpinLocal (matchedCapChartFn (A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩) δ)
          (A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩) := by
  have h := baseMarked_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
    e₁₀ e₂₀ he₁₀ he₂₀ hm
  have hb₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩ z =
      A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩ z :=
    fun z hz => h.1 z (Metric.ball_subset_closedBall hz)
  have hb₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩ z =
      A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩ z :=
    fun z hz => h.2 z (Metric.ball_subset_closedBall hz)
  rw [matchedCapChartFn_congr δ hb₁, matchedCapChartFn_congr δ hb₂]
  congr 1
  · exact chartSpinLocal_congr Metric.isOpen_ball
      ((matchedCapChartFn_tsupport_subset _ _).trans closedBall_half_subset_ball) hb₁
  · exact chartSpinLocal_congr Metric.isOpen_ball
      ((matchedCapChartFn_tsupport_subset _ _).trans closedBall_half_subset_ball) hb₂

/-- **The C4 gate with the matched cap.** h⁰ inputs: the two bases and the grafted fibres
(eventually in `n`) only. If the double difference
`[log det Δ_S(flatFibre₁) − log det Δ_S(flatFibre₀)] − [log det Δ_S(mcap₁) − log det Δ_S(mcap₀)]`
(matched caps `matchedCappedDensity`, cap lengths `Lcap n`) tends to `0`, `Theorem312Compact`
holds. -/
theorem theorem312Compact_of_flatMatchedCapDoubleDifference
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀)
    (Lcap : ℕ → ℝ)
    (hfib₁ : ∀ᶠ n in atTop, FibreSpinNoHarmonic B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hfib₀ : ∀ᶠ n in atTop, FibreSpinNoHarmonic B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop
        (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
  unfold CitedInputs.Theorem312Compact
  have key : ∀ᶠ n in atTop,
      (flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) +
        (CitedInputs.baseSpinLogDet S₁ hcharts₁ A₁ P₁ -
          CitedInputs.baseSpinLogDet S₀ hcharts₀ A₀ P₀) =
      CitedInputs.plumbingSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        CitedInputs.plumbingSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
    filter_upwards [hfib₁, hfib₀] with n h₁ h₀
    have f₁ := flatFibre_sub_plumbing B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ h₁
      (flatFibreSpinNoHarmonic_of_fibre _ _ _ _ _ _ _ _ _ _ h₁)
    have f₀ := flatFibre_sub_plumbing B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ h₀
      (flatFibreSpinNoHarmonic_of_fibre _ _ _ _ _ _ _ _ _ _ h₀)
    have c₁ := matchedCappedBase_sub_base B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) hbase₁
    have c₀ := matchedCappedBase_sub_base B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n) hbase₀
    have hf := fibreLocal_eq_of_matched B₁ S₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁)
      (he₂₁ ▸ hcharts₁ e₂₁) A₁ B₀ S₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀
      (τ n) hm
    have hc := baseLocalMatched_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁
      he₂₁ e₁₀ e₂₀ he₁₀ he₂₀ hm (capRadius (Lcap n))
    rw [hf] at f₁
    rw [hc] at c₁
    linarith
  have h := hdd.add_const (CitedInputs.baseSpinLogDet S₁ hcharts₁ A₁ P₁ -
    CitedInputs.baseSpinLogDet S₀ hcharts₀ A₀ P₀)
  rw [zero_add] at h
  exact h.congr' key

/-- **The C3 gate with the matched cap** (scalar; connected bases, no h⁰ input). -/
theorem theorem311Compact_of_flatMatchedCapDoubleDifference [ConnectedSpace X₁]
    [ConnectedSpace X₀]
    (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
    (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
    (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀)
    (Lcap : ℕ → ℝ)
    (hdd : Tendsto (fun n =>
      flatFibreStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        flatFibreStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ -
        (matchedCappedBaseStructureConst B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          matchedCappedBaseStructureConst B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) atTop
        (𝓝 0)) :
    CitedInputs.Theorem311Compact B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀ hfirst₀
      hsecond₀ A₀ τ := by
  unfold CitedInputs.Theorem311Compact
  have key : ∀ n,
      (flatFibreStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        flatFibreStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ -
        (matchedCappedBaseStructureConst B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          matchedCappedBaseStructureConst B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) +
        (CitedInputs.baseStructureConst S₁ hcharts₁ A₁ -
          CitedInputs.baseStructureConst S₀ hcharts₀ A₀) =
      CitedInputs.plumbingStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        CitedInputs.plumbingStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ := by
    intro n
    have f₁ := flatFibre_sub_plumbing_scalar B₁ (τ n) S₁ hcharts₁ A₁ hfirst₁ hsecond₁
    have f₀ := flatFibre_sub_plumbing_scalar B₀ (τ n) S₀ hcharts₀ A₀ hfirst₀ hsecond₀
    have c₁ := matchedCappedBase_sub_base_scalar B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n)
    have c₀ := matchedCappedBase_sub_base_scalar B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n)
    have hf := fibreLocal_eq_of_matched_scalar B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀
      hfirst₀ hsecond₀ A₀ (τ n) hm
    have hc := baseLocalMatched_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁
      he₂₁ e₁₀ e₂₀ he₁₀ he₂₀ hm (capRadius (Lcap n))
    rw [hf] at f₁
    rw [hc] at c₁
    linarith
  have h := hdd.add_const (CitedInputs.baseStructureConst S₁ hcharts₁ A₁ -
    CitedInputs.baseStructureConst S₀ hcharts₀ A₀)
  rw [zero_add] at h
  exact h.congr key

end Gates

end ArithCoh.Jorgenson.Gluing
