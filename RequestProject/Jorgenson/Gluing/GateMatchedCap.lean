module

public import RequestProject.Jorgenson.Gluing.DirichletCancelMetric
public import RequestProject.Jorgenson.Gluing.GateCleanupConvexCapGate
public import RequestProject.Jorgenson.Gluing.CapLichnerowiczMode

/-!
# The matched convex cap (T5 repair, part 1): curvature and the chart weight

`DirichletCancelMetric.matchedCappedDensity a δ = logCut·a + (1 - logCut)·capProfile' δ` glues the
convex cap in with the fibre's own end cutoff `endCutoff (log |z|)`, so that it agrees with the
flat-neck fibre density on the whole exterior collar (`flatNeckDensity_eq_matchedCappedDensity`).
This file redoes, for it, the chart-level part of `GateCleanupCapProfile` /
`GateCleanupConvexCapGate`:

* **Curvature / Lichnerowicz.** On `|z| < ¼` the matched density *is* `capProfile' δ`
  (`matchedCappedDensity_inner`), so `log` of it is eventually `log capProfile'`
  (`matchedCappedDensity_eventuallyEq`), and the cap convexity
  (`matchedCappedDensity_laplacian_log_nonpos`, `…_curvature_nonneg`, `…_laplacian_log_neg`),
  the round cap (`matchedCappedDensity_cap`), the warped-product form
  `e^{2φ(s)} = |z|² ρ(z)` (`exp_two_capPhi_matched`), the curvature in the cylinder variable
  (`matchedCappedDensity_curvature_eq`) and the Lichnerowicz Robin sign `b_ν ≥ 0`
  (`matchedCap_lichnerowicz_robin_nonneg`, which is `capLichnerowicz_robin_nonneg` read for the
  matched cap) hold verbatim.
* **The chart weight** `matchedCapChartFn a δ = log(matchedCappedDensity a δ / a)` on the unit
  disk: support in `|z| ≤ ½`, smoothness, congruence, `e^Φ a = matchedCappedDensity`
  (`exp_matchedCapChartFn_mul`), and it agrees with `capChartFn'` off the band `¼ < |z| < ½`
  (`matchedCapChartFn_eq_capChartFn'`).
* `markedMatchedCapWeight`, `twoMatchedCapWeight` with their chart readings and support.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.DirichletCancel

/-! ### Curvature of the matched cap (= the convex cap on `|z| < ¼`) -/

section Curvature

theorem matchedCappedDensity_eventuallyEq {a : ℂ → ℝ} {δ : ℝ} {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (fun w => Real.log (matchedCappedDensity a δ w)) =ᶠ[𝓝 z]
      fun w => Real.log (capProfile' δ w) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) (1 / 4) by
    simpa using hz)] with w hw
  have hw' : ‖w‖ < 1 / 4 := by simpa using hw
  rw [matchedCappedDensity_inner a δ hw'.le]

/-- **Cap convexity of the matched cap**: `Δ_eucl log ρ ≤ 0` on the whole capped region. -/
theorem matchedCappedDensity_laplacian_log_nonpos (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z‖ < 1 / 4) :
    chartHeatMetricJetLaplacian (fun w => Real.log (matchedCappedDensity a δ w)) z ≤ 0 := by
  rw [chartHeatMetricJetLaplacian_congr (matchedCappedDensity_eventuallyEq hz)]
  exact capProfile'_laplacian_log_nonpos hδ z

/-- Curvature `K = -Δ log ρ/(2ρ) ≥ 0` of the matched cap on `|z| < ¼`. -/
theorem matchedCappedDensity_curvature_nonneg (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z‖ < 1 / 4) (ha : 0 < a z) :
    0 ≤ -chartHeatMetricJetLaplacian (fun w => Real.log (matchedCappedDensity a δ w)) z /
      (2 * matchedCappedDensity a δ z) :=
  div_nonneg (neg_nonneg.mpr (matchedCappedDensity_laplacian_log_nonpos a hδ hz))
    (by have := matchedCappedDensity_pos a hδ ha; linarith)

/-- Strict positivity of the curvature on `|z|² < 2δ²`, `2δ² ≤ 1/16`. -/
theorem matchedCappedDensity_laplacian_log_neg (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : 2 * δ ^ 2 ≤ 1 / 16) {z : ℂ} (hz : ‖z‖ ^ 2 < 2 * δ ^ 2) :
    chartHeatMetricJetLaplacian (fun w => Real.log (matchedCappedDensity a δ w)) z < 0 := by
  have hz' : ‖z‖ < 1 / 4 := by
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg z]
  rw [chartHeatMetricJetLaplacian_congr (matchedCappedDensity_eventuallyEq hz')]
  exact capProfile'_laplacian_log_neg hδ hz

/-- **The round cap** `e^C (|z|² + δ²)⁻¹` on `|z| ≤ δ ≤ ¼`. -/
theorem matchedCappedDensity_cap (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {z : ℂ}
    (hz : ‖z‖ ≤ δ) : matchedCappedDensity a δ z = Real.exp capConst / (‖z‖ ^ 2 + δ ^ 2) := by
  rw [matchedCappedDensity_inner a δ (hz.trans hδ'), capProfile'_cap hδ hz]

/-- **Warped-product form of the matched cap**: `e^{2φ(s)} = |z|² ρ(z)` at `|z| = e^s ≤ ¼`. -/
theorem exp_two_capPhi_matched (a : ℂ → ℝ) {δ s : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z‖ = Real.exp s) (hz4 : ‖z‖ ≤ 1 / 4) :
    Real.exp (2 * capPhi δ s) = ‖z‖ ^ 2 * matchedCappedDensity a δ z := by
  rw [matchedCappedDensity_inner a δ hz4, exp_two_capPhi hδ hz]

/-- **Curvature of the matched cap in the cylinder variable**: `K = -φ'' e^{-2φ}` on `|z| < ¼`. -/
theorem matchedCappedDensity_curvature_eq (a : ℂ → ℝ) {δ s : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z‖ = Real.exp s) (hz4 : ‖z‖ < 1 / 4) :
    -chartHeatMetricJetLaplacian (fun w => Real.log (matchedCappedDensity a δ w)) z /
        (2 * matchedCappedDensity a δ z) =
      -capPhiDD δ s * Real.exp (-(2 * capPhi δ s)) := by
  rw [chartHeatMetricJetLaplacian_congr (matchedCappedDensity_eventuallyEq hz4),
    matchedCappedDensity_inner a δ hz4.le]
  exact capProfile'_curvature_eq hδ hz

/-- **`b_ν ≥ 0` for the matched cap** (Lichnerowicz, `capLichnerowicz_robin_nonneg`). The cap
region `s ≤ S` with `e^S ≤ ¼` carries exactly the matched density
`e^{2φ(s)} |dζ|² = matchedCappedDensity a δ |dz|²` (`exp_two_capPhi_matched`), so a NS mode
solution of `S + μ` (`μ ≥ 0`) there with tip condition `v v' → 0`, cut on the flat cylinder
(`e^{2S} ≥ 2δ²`), has `b_ν = u'(S)/u(S) ≥ 0`. -/
theorem matchedCap_lichnerowicz_robin_nonneg (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {ν μ S : ℝ}
    (hμ : 0 ≤ μ) {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Iic S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Iic S, HasDerivAt u'
      (capPhiD δ s * u' s +
        (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * u s) s)
    (htip : Tendsto (fun s => capConj (capPhi δ) u s *
      capConjD (capPhi δ) (capPhiD δ) u u' s) atBot (𝓝 0))
    (hcyl : 2 ≤ capTau δ S) (hS4 : Real.exp S ≤ 1 / 4) (hS : u S ≠ 0) :
    (∀ s ∈ Iic S, ∀ z : ℂ, ‖z‖ = Real.exp s →
        Real.exp (2 * capPhi δ s) = ‖z‖ ^ 2 * matchedCappedDensity a δ z) ∧
      0 ≤ u' S / u S ∧ -u' S = -(u' S / u S) * u S := by
  refine ⟨fun s hs z hz => exp_two_capPhi_matched a hδ hz ?_,
    capLichnerowicz_robin_nonneg hδ hμ hu hu' htip hcyl hS⟩
  rw [hz]
  exact (Real.exp_le_exp.mpr hs).trans hS4

end Curvature

/-! ### The matched capping weight on a marked disk -/

section Cap

/-- **The matched capping weight** `log(matchedCappedDensity / a)` on the unit disk. -/
def matchedCapChartFn (a : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then Real.log (matchedCappedDensity a δ z / a z) else 0

theorem matchedCapChartFn_eq_zero_of_half_le (a : ℂ → ℝ) (δ : ℝ) {z : ℂ}
    (hz : (1 / 2 : ℝ) ≤ ‖z‖) : matchedCapChartFn a δ z = 0 := by
  classical
  unfold matchedCapChartFn
  split_ifs
  · rw [matchedCappedDensity_outer a δ hz, log_div_self]
  · rfl

/-- **Support lemma.** The matched capping weight is supported in `|z| ≤ ½`. -/
theorem matchedCapChartFn_tsupport_subset (a : ℂ → ℝ) (δ : ℝ) :
    tsupport (matchedCapChartFn a δ) ⊆ Metric.closedBall 0 (1 / 2) :=
  closure_minimal (fun z hz => by
    by_contra h
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
    exact hz (matchedCapChartFn_eq_zero_of_half_le a δ h.le)) Metric.isClosed_closedBall

theorem matchedCapChartFn_hasCompactSupport (a : ℂ → ℝ) (δ : ℝ) :
    HasCompactSupport (matchedCapChartFn a δ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (matchedCapChartFn_tsupport_subset a δ)

theorem matchedCapChartFn_contDiff (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z) :
    ContDiff ℝ ∞ (matchedCapChartFn a δ) := by
  classical
  refine contDiff_of_contDiffOn_of_tsupport_subset Metric.isOpen_ball ?_
    ((matchedCapChartFn_tsupport_subset a δ).trans closedBall_half_subset_ball)
  have hd : ContDiffOn ℝ ∞ (matchedCappedDensity a δ) (Metric.ball 0 1) :=
    matchedCappedDensity_contDiffOn hδ ha
  have h := (hd.div ha fun z hz => (hp z hz).ne').log fun z hz =>
    (div_pos (matchedCappedDensity_pos a hδ (hp z hz)) (hp z hz)).ne'
  refine h.congr fun z hz => ?_
  simp [matchedCapChartFn, hz]

theorem matchedCapChartFn_congr {a a' : ℂ → ℝ} (δ : ℝ)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, a z = a' z) :
    matchedCapChartFn a δ = matchedCapChartFn a' δ := by
  classical
  funext z
  unfold matchedCapChartFn
  split_ifs with hz
  · simp only [matchedCappedDensity, h z hz]
  · rfl

/-- `e^Φ a = matchedCappedDensity a δ` on the unit disk. -/
theorem exp_matchedCapChartFn_mul (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (ha : 0 < a z) :
    Real.exp (matchedCapChartFn a δ z) * a z = matchedCappedDensity a δ z := by
  classical
  simp only [matchedCapChartFn, if_pos hz]
  rw [Real.exp_log (div_pos (matchedCappedDensity_pos a hδ ha) ha), div_mul_cancel₀ _ ha.ne']

/-- The matched and the old convex capping weights agree off the band `¼ < |z| < ½`. -/
theorem matchedCapChartFn_eq_capChartFn' (a : ℂ → ℝ) (δ : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 4 ∨ (1 / 2 : ℝ) ≤ ‖z‖) :
    matchedCapChartFn a δ z = capChartFn' a δ z := by
  classical
  unfold matchedCapChartFn capChartFn'
  split_ifs
  · rw [matchedCappedDensity_eq_cappedDensity' a δ hz]
  · rfl

/-- The matched capping weight of a marked chart `j` whose target contains the closed unit disk. -/
def markedMatchedCapWeight {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    (𝔛 : LineAtlas 𝔐) (j : 𝔛.ι) (a : ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 1)) (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a z)
    (hdisk : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ComplexFibreSmoothWeight 𝔛 :=
  chartSupportedWeight 𝔛 j (matchedCapChartFn a δ) (matchedCapChartFn_contDiff a hδ ha hp)
    (matchedCapChartFn_hasCompactSupport a δ)
    ((matchedCapChartFn_tsupport_subset a δ).trans
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans hdisk))

end Cap

section CappedGeneric

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
  (𝔛 : LineAtlas 𝔐) (e₁ e₂ : 𝔛.ι) (a₁ a₂ : ℂ → ℝ) (δ : ℝ) (hδ : 0 < δ)
  (ha₁ : ContDiffOn ℝ ∞ a₁ (Metric.ball 0 1)) (hp₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₁ z)
  (ha₂ : ContDiffOn ℝ ∞ a₂ (Metric.ball 0 1)) (hp₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₂ z)
  (hd₁ : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 e₁).target)
  (hd₂ : Metric.closedBall (0 : ℂ) 1 ⊆ (complexFibreLineFrameChart 𝔛 e₂).target)

/-- The sum of the matched capping weights of two marked charts. -/
def twoMatchedCapWeight : ComplexFibreSmoothWeight 𝔛 :=
  addWeight (markedMatchedCapWeight 𝔛 e₁ a₁ δ hδ ha₁ hp₁ hd₁)
    (markedMatchedCapWeight 𝔛 e₂ a₂ δ hδ ha₂ hp₂ hd₂)

theorem twoMatchedCapWeight_chart_first
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (twoMatchedCapWeight 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).chart e₁ =
      matchedCapChartFn a₁ δ := by
  funext z
  rw [twoMatchedCapWeight, addWeight_chart, markedMatchedCapWeight, markedMatchedCapWeight,
    chartSupportedWeight_chart, chartSupportedWeight_chart_of_disjoint 𝔛 _ _ _ hdis.symm]
  simp

theorem twoMatchedCapWeight_chart_second
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (twoMatchedCapWeight 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).chart e₂ =
      matchedCapChartFn a₂ δ := by
  funext z
  rw [twoMatchedCapWeight, addWeight_chart, markedMatchedCapWeight, markedMatchedCapWeight,
    chartSupportedWeight_chart, chartSupportedWeight_chart_of_disjoint 𝔛 _ _ _ hdis]
  simp

/-- **Support lemma.** The matched capped weight lives in the two marked chart sources. -/
theorem twoMatchedCapWeight_tsupport_subset :
    tsupport (twoMatchedCapWeight 𝔛 e₁ e₂ a₁ a₂ δ hδ ha₁ hp₁ ha₂ hp₂ hd₁ hd₂).fn ⊆
      (complexFibreLineFrameChart 𝔛 e₁).source ∪ (complexFibreLineFrameChart 𝔛 e₂).source :=
  (tsupport_add_subset _ _).trans (union_subset_union
    (chartSupportedWeight_tsupport_subset 𝔛 e₁ _ _ _)
    (chartSupportedWeight_tsupport_subset 𝔛 e₂ _ _ _))

end CappedGeneric

end ArithCoh.Jorgenson.Gluing
