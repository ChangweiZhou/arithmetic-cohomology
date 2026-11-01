module

public import RequestProject.Jorgenson.Gluing.GateCleanupCapProfile
public import RequestProject.Jorgenson.Gluing.GateCleanupZeroModes

/-!
# The C3/C4 gates with the convex cap `cappedDensity'`

The capped-base construction of `FlatNeckMetric.lean` redone with the convex cap profile
`cappedDensity'` (`GateCleanupCapProfile.lean`, curvature `≥ 0` on the whole capped region):

* `capChartFn'` (weight `log(cappedDensity'/a)` on the unit disk), its support in `|z| ≤ ½`
  (`capChartFn'_tsupport_subset`), smoothness and congruence; `markedCapWeight'`,
  `twoCapWeight'` with their chart readings and support.
* `cappedBaseWeight'`, `cappedBaseWeightScalar'`, `cappedBaseMetric'`, `cappedBaseSpinLogDet'`,
  `cappedBaseStructureConst'`, `CappedBaseSpinNoHarmonic'` (derived from the base condition:
  `cappedBaseSpinNoHarmonic'_of_base`).
* Polyakov to the convex cap (`cappedBase'_sub_base`, `cappedBase'_sub_base_scalar`), matched
  pairs (`cappedBaseWeight'_chart_eq_of_matched`, `baseLocal'_eq_of_matched`).
* Gates `theorem312Compact_of_flatConvexCapDoubleDifference` (h⁰ inputs: bases and grafted
  fibres only) and `theorem311Compact_of_flatConvexCapDoubleDifference`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

/-! ### The convex capping weight on a marked disk -/

section Cap

/-- **The convex capping weight** `log(cappedDensity' / a)` on the unit disk. -/
def capChartFn' (a : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then Real.log (cappedDensity' a δ z / a z) else 0

theorem capChartFn'_eq_zero_of_half_le (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    capChartFn' a δ z = 0 := by
  classical
  unfold capChartFn'
  split_ifs
  · rw [cappedDensity'_outer a δ hz, log_div_self]
  · rfl

/-- **Support lemma.** The convex capping weight is supported in `|z| ≤ ½`. -/
theorem capChartFn'_tsupport_subset (a : ℂ → ℝ) (δ : ℝ) :
    tsupport (capChartFn' a δ) ⊆ Metric.closedBall 0 (1 / 2) :=
  closure_minimal (fun z hz => by
    by_contra h
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
    exact hz (capChartFn'_eq_zero_of_half_le a δ h.le)) Metric.isClosed_closedBall

theorem capChartFn'_hasCompactSupport (a : ℂ → ℝ) (δ : ℝ) :
    HasCompactSupport (capChartFn' a δ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (capChartFn'_tsupport_subset a δ)

theorem capChartFn'_contDiff (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z) :
    ContDiff ℝ ∞ (capChartFn' a δ) := by
  classical
  refine contDiff_of_contDiffOn_of_tsupport_subset Metric.isOpen_ball ?_
    ((capChartFn'_tsupport_subset a δ).trans closedBall_half_subset_ball)
  have hd : ContDiffOn ℝ ∞ (cappedDensity' a δ) (Metric.ball 0 1) :=
    (outerCut_contDiff.contDiffOn.mul ha).add
      ((contDiffOn_const.sub outerCut_contDiff.contDiffOn).mul
        (capProfile'_contDiff hδ).contDiffOn)
  have h := (hd.div ha fun z hz => (hp z hz).ne').log fun z hz =>
    (div_pos (cappedDensity'_pos a hδ (hp z hz)) (hp z hz)).ne'
  refine h.congr fun z hz => ?_
  simp [capChartFn', hz]

theorem capChartFn'_congr {a a' : ℂ → ℝ} (δ : ℝ) (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, a z = a' z) :
    capChartFn' a δ = capChartFn' a' δ := by
  classical
  funext z
  unfold capChartFn'
  split_ifs with hz
  · simp only [cappedDensity', h z hz]
  · rfl

/-- The convex capping weight of a marked chart `j` whose target contains the closed unit disk. -/
def markedCapWeight' {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    (𝔛 : LineAtlas 𝔐) (j : 𝔛.ι) (a : ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z)
    (hdisk : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ComplexFibreSmoothWeight 𝔛 :=
  chartSupportedWeight 𝔛 j (capChartFn' a δ) (capChartFn'_contDiff a hδ ha hp)
    (capChartFn'_hasCompactSupport a δ)
    ((capChartFn'_tsupport_subset a δ).trans
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans hdisk))

end Cap

section CappedGeneric

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
  (𝔛 : LineAtlas 𝔐) (e₁ e₂ : 𝔛.ι) (a₁ a₂ : ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ)
  (ha₁ : ContDiffOn ℝ ∞ a₁ (Metric.ball 0 1)) (hp₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₁ z)
  (ha₂ : ContDiffOn ℝ ∞ a₂ (Metric.ball 0 1)) (hp₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₂ z)
  (hd₁ : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 e₁).target)
  (hd₂ : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 e₂).target)

/-- The sum of the convex capping weights of two marked charts. -/
def twoCapWeight' : ComplexFibreSmoothWeight 𝔛 :=
  addWeight (markedCapWeight' 𝔛 e₁ a₁ δ hδ ha₁ hp₁ hd₁)
    (markedCapWeight' 𝔛 e₂ a₂ δ hδ ha₂ hp₂ hd₂)

theorem twoCapWeight'_chart_first
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (twoCapWeight' 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).chart e₁ = capChartFn' a₁ δ := by
  funext z
  rw [twoCapWeight', addWeight_chart, markedCapWeight', markedCapWeight',
    chartSupportedWeight_chart, chartSupportedWeight_chart_of_disjoint 𝔛 _ _ _ hdis.symm]
  simp

theorem twoCapWeight'_chart_second
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (twoCapWeight' 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).chart e₂ = capChartFn' a₂ δ := by
  funext z
  rw [twoCapWeight', addWeight_chart, markedCapWeight', markedCapWeight',
    chartSupportedWeight_chart, chartSupportedWeight_chart_of_disjoint 𝔛 _ _ _ hdis]
  simp

/-- **Support lemma.** The convex capped weight lives in the two marked chart sources. -/
theorem twoCapWeight'_tsupport_subset :
    tsupport (twoCapWeight' 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).fn ⊆
      (complexFibreLineFrameChart 𝔛 e₁).source ∪ (complexFibreLineFrameChart 𝔛 e₂).source :=
  (tsupport_add_subset _ _).trans (union_subset_union
    (chartSupportedWeight_tsupport_subset 𝔛 e₁ _ _ _)
    (chartSupportedWeight_tsupport_subset 𝔛 e₂ _ _ _))

end CappedGeneric

/-! ### The convex-capped bases -/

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

/-- **The convex-capped base weight on the spin charts** (cap radius `capRadius L`). -/
def cappedBaseWeight' (L : ℝ) : ComplexFibreSmoothWeight (PaperJ.surfaceScalarAtlas S) :=
  twoCapWeight' _ e₁ e₂ (A.weight ⟨S.chart e₁, hcharts e₁⟩) (A.weight ⟨S.chart e₂, hcharts e₂⟩)
    (capRadius L) (capRadius_pos L)
    (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (marked_first_disk B S e₁ he₁) (marked_second_disk B S e₂ he₂)

theorem cappedBaseWeight'_chart_first (L : ℝ) :
    (cappedBaseWeight' B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ =
      capChartFn' (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) :=
  twoCapWeight'_chart_first _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeight'_chart_second (L : ℝ) :
    (cappedBaseWeight' B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ =
      capChartFn' (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) :=
  twoCapWeight'_chart_second _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeight'_tsupport_subset (L : ℝ) :
    tsupport (cappedBaseWeight' B S hcharts A e₁ e₂ he₁ he₂ L).fn ⊆
      (S.chart e₁).source ∪ (S.chart e₂).source :=
  twoCapWeight'_tsupport_subset _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The same convex capped weight on the scalar charts of the base (for C3). -/
def cappedBaseWeightScalar' (L : ℝ) :
    ComplexFibreSmoothWeight (CitedInputs.baseLineAtlas S hcharts A) :=
  twoCapWeight' _ e₁ e₂ (A.weight ⟨S.chart e₁, hcharts e₁⟩) (A.weight ⟨S.chart e₂, hcharts e₂⟩)
    (capRadius L) (capRadius_pos L)
    (baseMetric_marked_smooth A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁))
    (baseMetric_marked_smooth A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂))
    (marked_first_disk B S e₁ he₁) (marked_second_disk B S e₂ he₂)

theorem cappedBaseWeightScalar'_chart_first (L : ℝ) :
    (cappedBaseWeightScalar' B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ =
      capChartFn' (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) :=
  twoCapWeight'_chart_first _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeightScalar'_chart_second (L : ℝ) :
    (cappedBaseWeightScalar' B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ =
      capChartFn' (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) :=
  twoCapWeight'_chart_second _ _ _ _ _ _ _ _ _ _ _ _ _ (marked_disjoint B S e₁ e₂ he₁ he₂)

theorem cappedBaseWeightScalar'_tsupport_subset (L : ℝ) :
    tsupport (cappedBaseWeightScalar' B S hcharts A e₁ e₂ he₁ he₂ L).fn ⊆
      (S.chart e₁).source ∪ (S.chart e₂).source :=
  twoCapWeight'_tsupport_subset _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **c of the convex-capped base** (scalar structure constant). -/
def cappedBaseStructureConst' (L : ℝ) : ℝ :=
  Lemma62Surface.structureConst (CitedInputs.baseLineAtlas S hcharts A)
    (CitedInputs.basePartition S hcharts A)
    ((cappedBaseWeightScalar' B S hcharts A e₁ e₂ he₁ he₂ L).conformalArea
      (CitedInputs.baseArea S hcharts A) 1)
    (CitedInputs.baseUnitMetric S hcharts A)

variable (P : SpinAtlas S)

/-- The convex-capped metric `e^Φ A` on the base charts. -/
abbrev cappedBaseMetric' (L : ℝ) : AtlasMetric S.chart :=
  PaperJ.conformalAtlasMetric S (CitedInputs.baseAtlasMetric S hcharts A)
    (cappedBaseWeight' B S hcharts A e₁ e₂ he₁ he₂ L)

/-- **log det Δ_S of the convex-capped base** (neck length `L`). -/
def cappedBaseSpinLogDet' (L : ℝ) : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas P) (spinAnalyticPartition P)
    (spinAnalyticArea P (cappedBaseMetric' B S hcharts A e₁ e₂ he₁ he₂ L))
    (spinAnalyticMetric P (cappedBaseMetric' B S hcharts A e₁ e₂ he₁ he₂ L)))

/-- h⁰(S) = 0 on the convex-capped base (spectral form). -/
def CappedBaseSpinNoHarmonic' (L : ℝ) : Prop :=
  IsEmpty (HeatZetaBridge.ZeroIndex
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas P)
      (spinAnalyticPartition P)
      (spinAnalyticArea P (cappedBaseMetric' B S hcharts A e₁ e₂ he₁ he₂ L))
      (spinAnalyticMetric P (cappedBaseMetric' B S hcharts A e₁ e₂ he₁ he₂ L))))

/-- Convex-capped h⁰ from base h⁰ (`zeroModeCard_metric_indep`). -/
theorem cappedBaseSpinNoHarmonic'_of_base (h0 : CitedInputs.BaseSpinNoHarmonic S hcharts A P)
    (L : ℝ) : CappedBaseSpinNoHarmonic' B S hcharts A e₁ e₂ he₁ he₂ P L :=
  isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h0

/-- **Base Polyakov to the convex cap** (spin). -/
theorem cappedBase'_sub_base (L : ℝ) (h0 : CitedInputs.BaseSpinNoHarmonic S hcharts A P) :
    cappedBaseSpinLogDet' B S hcharts A e₁ e₂ he₁ he₂ P L -
        CitedInputs.baseSpinLogDet S hcharts A P =
      (chartSpinLocal (capChartFn' (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) +
        chartSpinLocal (capChartFn' (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
          (A.weight ⟨S.chart e₂, hcharts e₂⟩)) / (24 * Real.pi) := by
  have h0₁ := cappedBaseSpinNoHarmonic'_of_base B S hcharts A e₁ e₂ he₁ he₂ P h0 L
  have h := surfaceSpinLogDet_conformal_chart_two S P (CitedInputs.baseAtlasMetric S hcharts A)
    (cappedBaseWeight' B S hcharts A e₁ e₂ he₁ he₂ L) (@Nat.card_of_isEmpty _ h0)
    (@Nat.card_of_isEmpty _ h0₁) (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂)
    (cappedBaseWeight'_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)
  rw [cappedBaseWeight'_chart_first, cappedBaseWeight'_chart_second] at h
  exact h

/-- **Base Polyakov to the convex cap** (scalar structure constant; connected base). -/
theorem cappedBase'_sub_base_scalar [ConnectedSpace X] (L : ℝ) :
    cappedBaseStructureConst' B S hcharts A e₁ e₂ he₁ he₂ L -
        CitedInputs.baseStructureConst S hcharts A =
      -((chartSpinLocal (capChartFn' (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) +
        chartSpinLocal (capChartFn' (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
          (A.weight ⟨S.chart e₂, hcharts e₂⟩)) / (12 * Real.pi)) := by
  have hsc : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
    unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _
  have h := structureConst_conformal_chart_two hsc (inferInstance : ConnectedSpace X)
    (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)
    (CitedInputs.baseUnitMetric S hcharts A) (fun _ _ => rfl)
    (cappedBaseWeightScalar' B S hcharts A e₁ e₂ he₁ he₂ L) (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂)
    (cappedBaseWeightScalar'_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)
  rw [cappedBaseWeightScalar'_chart_first, cappedBaseWeightScalar'_chart_second] at h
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

/-- **Matched pairs, convex capped weights in the marked charts.** -/
theorem cappedBaseWeight'_chart_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) (L : ℝ) :
    (cappedBaseWeight' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L).chart e₁₁ =
        (cappedBaseWeight' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L).chart e₁₀ ∧
      (cappedBaseWeight' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L).chart e₂₁ =
        (cappedBaseWeight' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L).chart e₂₀ := by
  have h := baseMarked_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
    e₁₀ e₂₀ he₁₀ he₂₀ hm
  rw [cappedBaseWeight'_chart_first, cappedBaseWeight'_chart_first,
    cappedBaseWeight'_chart_second, cappedBaseWeight'_chart_second]
  exact ⟨capChartFn'_congr _ fun z hz => h.1 z (Metric.ball_subset_closedBall hz),
    capChartFn'_congr _ fun z hz => h.2 z (Metric.ball_subset_closedBall hz)⟩

/-- **The convex-cap base local terms of a matched pair agree**, for every cap radius. -/
theorem baseLocal'_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) (δ : ℝ) :
    chartSpinLocal (capChartFn' (A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩) δ)
          (A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩) +
        chartSpinLocal (capChartFn' (A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩) δ)
          (A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩) =
      chartSpinLocal (capChartFn' (A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩) δ)
          (A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩) +
        chartSpinLocal (capChartFn' (A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩) δ)
          (A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩) := by
  have h := baseMarked_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
    e₁₀ e₂₀ he₁₀ he₂₀ hm
  have hb₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩ z =
      A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩ z :=
    fun z hz => h.1 z (Metric.ball_subset_closedBall hz)
  have hb₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩ z =
      A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩ z :=
    fun z hz => h.2 z (Metric.ball_subset_closedBall hz)
  rw [capChartFn'_congr δ hb₁, capChartFn'_congr δ hb₂]
  congr 1
  · exact chartSpinLocal_congr Metric.isOpen_ball
      ((capChartFn'_tsupport_subset _ _).trans closedBall_half_subset_ball) hb₁
  · exact chartSpinLocal_congr Metric.isOpen_ball
      ((capChartFn'_tsupport_subset _ _).trans closedBall_half_subset_ball) hb₂

/-- **The C4 gate with the convex cap.** h⁰ inputs: the two bases and the grafted fibres
(eventually in `n`) only. If the double difference
`[log det Δ_S(flatFibre₁) − log det Δ_S(flatFibre₀)] − [log det Δ_S(cap'₁) − log det Δ_S(cap'₀)]`
(convex caps `cappedDensity'`, cap lengths `Lcap n`) tends to `0`, `Theorem312Compact` holds. -/
theorem theorem312Compact_of_flatConvexCapDoubleDifference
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
        (cappedBaseSpinLogDet' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
  unfold CitedInputs.Theorem312Compact
  have key : ∀ᶠ n in atTop,
      (flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) +
        (CitedInputs.baseSpinLogDet S₁ hcharts₁ A₁ P₁ -
          CitedInputs.baseSpinLogDet S₀ hcharts₀ A₀ P₀) =
      CitedInputs.plumbingSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        CitedInputs.plumbingSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
    filter_upwards [hfib₁, hfib₀] with n h₁ h₀
    have f₁ := flatFibre_sub_plumbing B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ h₁
      (flatFibreSpinNoHarmonic_of_fibre _ _ _ _ _ _ _ _ _ _ h₁)
    have f₀ := flatFibre_sub_plumbing B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ h₀
      (flatFibreSpinNoHarmonic_of_fibre _ _ _ _ _ _ _ _ _ _ h₀)
    have c₁ := cappedBase'_sub_base B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) hbase₁
    have c₀ := cappedBase'_sub_base B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n) hbase₀
    have hf := fibreLocal_eq_of_matched B₁ S₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁)
      (he₂₁ ▸ hcharts₁ e₂₁) A₁ B₀ S₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀
      (τ n) hm
    have hc := baseLocal'_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
      e₁₀ e₂₀ he₁₀ he₂₀ hm (capRadius (Lcap n))
    rw [hf] at f₁
    rw [hc] at c₁
    linarith
  have h := hdd.add_const (CitedInputs.baseSpinLogDet S₁ hcharts₁ A₁ P₁ -
    CitedInputs.baseSpinLogDet S₀ hcharts₀ A₀ P₀)
  rw [zero_add] at h
  exact h.congr' key

/-- **The C3 gate with the convex cap** (scalar; connected bases, no h⁰ input). -/
theorem theorem311Compact_of_flatConvexCapDoubleDifference [ConnectedSpace X₁]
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
        (cappedBaseStructureConst' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          cappedBaseStructureConst' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) atTop
        (𝓝 0)) :
    CitedInputs.Theorem311Compact B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀ hfirst₀
      hsecond₀ A₀ τ := by
  unfold CitedInputs.Theorem311Compact
  have key : ∀ n,
      (flatFibreStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        flatFibreStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ -
        (cappedBaseStructureConst' B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          cappedBaseStructureConst' B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) +
        (CitedInputs.baseStructureConst S₁ hcharts₁ A₁ -
          CitedInputs.baseStructureConst S₀ hcharts₀ A₀) =
      CitedInputs.plumbingStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        CitedInputs.plumbingStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ := by
    intro n
    have f₁ := flatFibre_sub_plumbing_scalar B₁ (τ n) S₁ hcharts₁ A₁ hfirst₁ hsecond₁
    have f₀ := flatFibre_sub_plumbing_scalar B₀ (τ n) S₀ hcharts₀ A₀ hfirst₀ hsecond₀
    have c₁ := cappedBase'_sub_base_scalar B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n)
    have c₀ := cappedBase'_sub_base_scalar B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n)
    have hf := fibreLocal_eq_of_matched_scalar B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀
      hfirst₀ hsecond₀ A₀ (τ n) hm
    have hc := baseLocal'_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
      e₁₀ e₂₀ he₁₀ he₂₀ hm (capRadius (Lcap n))
    rw [hf] at f₁
    rw [hc] at c₁
    linarith
  have h := hdd.add_const (CitedInputs.baseStructureConst S₁ hcharts₁ A₁ -
    CitedInputs.baseStructureConst S₀ hcharts₀ A₀)
  rw [zero_add] at h
  exact h.congr key

end Gates

end ArithCoh.Jorgenson.Gluing
