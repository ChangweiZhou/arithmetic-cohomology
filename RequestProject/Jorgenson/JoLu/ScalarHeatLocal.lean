module

public import RequestProject.Jorgenson.Gluing.PairPolyakov
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusCurvatureLaw

/-!
# The area-log heat coefficient is invariant under a localized conformal change

For a smooth weight `W` on an AtlasPort surface whose support is localized in the chart sources
`J` (a `LocalizingFamily`, e.g. one chart source, or two disjoint ones), the area-log heat
coefficient `Re ∑ ∫ ρ Δ_eucl log A` of the conformal density `e^W A` equals that of `A`
(`areaLog_re_conformal_of_localizing`, `areaLog_re_conformal_one`, `areaLog_re_conformal_two`).

Proof: the coefficient does not depend on the partition (`ZetaZeroGenus.areaLog_re_eq_familyIntegral`);
the conformal law gives `areaLog(e^W A) = areaLog(A) + ∑ ∫ ρ Δ W`
(`weightedHeatAreaLogIntegral_conformal`); in the localized partition of `PairPolyakov`, the chart
weights are `[k ∈ J]` on `tsupport W` (`localizedPartition_mul_chart` and continuity), so the
correction is `∑_{j∈J} ∫ Δ W_j`, and each `W_j` is a compactly supported smooth function on `ℂ`,
whose Laplacian integrates to `0` (`integral_chartLap_eq_zero`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarHeat

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence ArithCoh.Jorgenson.Gluing

/-! ### `∫ Δ F = 0` for compactly supported smooth `F` -/

theorem integral_fderiv_fderiv_eq_zero {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (v : ℂ) :
    ∫ z, fderiv ℝ (fderiv ℝ F) z v v = 0 := by
  have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  set g : ℂ → ℝ := fun z => fderiv ℝ F z v with hgdef
  have hg : ContDiff ℝ ∞ g := hF1.clm_apply contDiff_const
  have hgc : HasCompactSupport g := hc.fderiv_apply ℝ v
  have hgd : ∀ z, fderiv ℝ g z v = fderiv ℝ (fderiv ℝ F) z v v := by
    intro z
    have hd : DifferentiableAt ℝ (fderiv ℝ F) z := (hF1.differentiable (by simp)) z
    rw [hgdef, fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := g) (v := v)
    (by simp)
    (by
      simp only [one_mul]
      exact Continuous.integrable_of_hasCompactSupport
        (hg1.continuous.clm_apply continuous_const) (hgc.fderiv_apply ℝ v))
    (by
      simp only [one_mul]
      exact hg.continuous.integrable_of_hasCompactSupport hgc)
    (differentiable_const _) (hg.differentiable (by simp))
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
    integral_zero, neg_zero] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun z => (hgd z).symm)

theorem integral_chartLap_eq_zero {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∫ z, chartHeatMetricJetLaplacian F z = 0 := by
  have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hF2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) := hF1.fderiv_right (by simp)
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ F)) := (hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hi : ∀ v : ℂ, Integrable fun z => fderiv ℝ (fderiv ℝ F) z v v := fun v =>
    Continuous.integrable_of_hasCompactSupport
      ((hF2.continuous.clm_apply continuous_const).clm_apply continuous_const)
      (hc2.mono fun z hz h0 => hz (by simp [h0]))
  unfold chartHeatMetricJetLaplacian
  rw [integral_add (hi 1) (hi Complex.I), integral_fderiv_fderiv_eq_zero hF hc,
    integral_fderiv_fderiv_eq_zero hF hc, add_zero]

theorem chartLap_eq_zero_of_not_mem_tsupport {F : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport F) :
    chartHeatMetricJetLaplacian F z = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hz
  rw [chartLap_congr hz]
  simp [chartHeatMetricJetLaplacian]

/-! ### Localized conformal changes -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- The area-log coefficient does not depend on the partition. -/
theorem areaLog_re_partition_indep (P P' : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) :
    (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re =
      (complexFibrePartitionHeatAreaLogIntegral 𝔛 P' A).re := by
  rw [areaLog_re_eq_familyIntegral 𝔛 P A (ChartWeightFamily.ofPartition 𝔛 P'),
    areaLog_re_eq_familyIntegral 𝔛 P' A (ChartWeightFamily.ofPartition 𝔛 P')]

/-- The conformal Laplacian term as a difference of area-log coefficients. -/
theorem lap_re_eq_areaLog_sub (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (W : ComplexFibreSmoothWeight 𝔛) :
    (W.weightedLaplacianIntegral P (fun _ _ => 1)).re =
      (complexFibrePartitionHeatAreaLogIntegral 𝔛 P (W.conformalArea A 1)).re -
        (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re := by
  have h := W.weightedHeatAreaLogIntegral_conformal P A 1 (fun _ _ => 1)
    (fun _ => continuousOn_const)
  rw [complexFibreWeightedHeatAreaLogIntegral_one,
    complexFibreWeightedHeatAreaLogIntegral_one] at h
  rw [h]
  simp

open scoped Classical in
/-- In a localized partition the chart weight times `Δ W` is `[k ∈ J] Δ W`. -/
theorem localized_mul_lap (P : ComplexFibreFiniteFramePartition 𝔛) (J : Finset 𝔛.ι)
    (ψ : 𝔛.ι → 𝔐 → ℝ) (hψ : LocalizingFamily J ψ) (W : ComplexFibreSmoothWeight 𝔛)
    (hW : ∀ p, W.fn p ≠ 0 → ∑ j ∈ J, ψ j p = 1)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1)
    (k : (localizedPartition P J ψ hψ).frames) (z : ℂ) :
    complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k z *
        chartHeatMetricJetLaplacian (W.chart k.val) z =
      if k.val ∈ J then chartHeatMetricJetLaplacian (W.chart k.val) z else 0 := by
  set c : ℝ := if k.val ∈ J then 1 else 0 with hcdef
  have hrhs : (if k.val ∈ J then chartHeatMetricJetLaplacian (W.chart k.val) z else 0) =
      c * chartHeatMetricJetLaplacian (W.chart k.val) z := by
    rw [hcdef]; split_ifs <;> simp
  rw [hrhs]
  by_cases hz : z ∈ tsupport (W.chart k.val)
  · congr 1
    have hcl : IsClosed
        {w | complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k w = c} :=
      isClosed_eq (complexFibrePartitionChartWeight_contDiff 𝔛 _ k).continuous continuous_const
    refine closure_minimal (fun w hw => ?_) hcl hz
    have h := localizedPartition_mul_chart P J ψ hψ W hW hWj k w
    have h' : complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k w *
        W.chart k.val w = c * W.chart k.val w := by
      rw [h, hcdef]; split_ifs <;> simp
    exact mul_right_cancel₀ (Function.mem_support.mp hw) h'
  · rw [chartLap_eq_zero_of_not_mem_tsupport hz, mul_zero, mul_zero]

/-- A localized weight is, in each localizing chart, a compactly supported smooth function. -/
theorem chart_hasCompactSupport_contDiff {J : Finset 𝔛.ι} {ψ : 𝔛.ι → 𝔐 → ℝ}
    (hψ : LocalizingFamily J ψ) (W : ComplexFibreSmoothWeight 𝔛)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1)
    {j : 𝔛.ι} (hj : j ∈ J) :
    HasCompactSupport (W.chart j) ∧ ContDiff ℝ ∞ (W.chart j) := by
  set e := complexFibreLineFrameChart 𝔛 j
  set K := e '' tsupport (ψ j)
  have hsub := hψ.support j hj
  have hK : IsCompact K :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn (e.continuousOn.mono hsub)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩; exact e.map_source (hsub hp)
  have hzero : ∀ z, z ∉ K → W.chart j z = 0 := by
    intro z hz
    by_contra h
    have ht : z ∈ e.target := by
      by_contra ht
      exact h (by unfold ComplexFibreSmoothWeight.chart; exact if_neg ht)
    rw [W.chart_of_mem j ht] at h
    have h1 := hWj j hj _ (e.map_target ht) h
    exact hz ⟨e.symm z, subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero),
      e.right_inv ht⟩
  refine ⟨HasCompactSupport.intro hK hzero, contDiff_iff_contDiffAt.2 fun z => ?_⟩
  by_cases ht : z ∈ e.target
  · exact ((W.chart_contDiffOn j).contDiffAt (e.open_target.mem_nhds ht))
  · have hzK : z ∉ K := fun h => ht (hKt h)
    have hev : W.chart j =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hzK) fun w hw => hzero w hw
    exact contDiffAt_const.congr_of_eventuallyEq hev

open scoped Classical in
/-- **The conformal Laplacian term of a localized weight vanishes** in the localized partition. -/
theorem lap_localizedPartition_eq_zero (P : ComplexFibreFiniteFramePartition 𝔛)
    (J : Finset 𝔛.ι) (ψ : 𝔛.ι → 𝔐 → ℝ) (hψ : LocalizingFamily J ψ)
    (W : ComplexFibreSmoothWeight 𝔛)
    (hW : ∀ p, W.fn p ≠ 0 → ∑ j ∈ J, ψ j p = 1)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1) :
    W.weightedLaplacianIntegral (localizedPartition P J ψ hψ) (fun _ _ => 1) = 0 := by
  unfold ComplexFibreSmoothWeight.weightedLaplacianIntegral
  refine Finset.sum_eq_zero fun k _ => ?_
  have hf : (fun z : ℂ => (((1 : ℝ) : ℂ) *
        complexFibrePartitionComplexWeightTest 𝔛 (localizedPartition P J ψ hψ) k z) *
        (chartHeatMetricJetLaplacian (W.chart k.val) z : ℂ)) =
      fun z => (((if k.val ∈ J then chartHeatMetricJetLaplacian (W.chart k.val) z else 0 : ℝ))
        : ℂ) := by
    funext z
    rw [← localized_mul_lap P J ψ hψ W hW hWj k z]
    change ((1 : ℝ) : ℂ) * (complexFibrePartitionChartWeight 𝔛 _ k z : ℂ) * _ = _
    push_cast; ring
  rw [hf, integral_complex_ofReal]
  by_cases hk : k.val ∈ J
  · obtain ⟨hc, hd⟩ := chart_hasCompactSupport_contDiff hψ W hWj hk
    simp only [hk, if_true]
    rw [integral_chartLap_eq_zero hd hc, Complex.ofReal_zero]
  · simp [hk]

/-- **Locality**: the area-log coefficient is unchanged by a localized conformal change. -/
theorem areaLog_re_conformal_of_localizing (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (W : ComplexFibreSmoothWeight 𝔛) (J : Finset 𝔛.ι)
    (ψ : 𝔛.ι → 𝔐 → ℝ) (hψ : LocalizingFamily J ψ)
    (hW : ∀ p, W.fn p ≠ 0 → ∑ j ∈ J, ψ j p = 1)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1) :
    (complexFibrePartitionHeatAreaLogIntegral 𝔛 P (W.conformalArea A 1)).re =
      (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re := by
  have h := lap_re_eq_areaLog_sub (localizedPartition P J ψ hψ) A W
  rw [lap_localizedPartition_eq_zero P J ψ hψ W hW hWj, Complex.zero_re,
    ← areaLog_re_partition_indep P (localizedPartition P J ψ hψ) A,
    ← areaLog_re_partition_indep P (localizedPartition P J ψ hψ) (W.conformalArea A 1)] at h
  linarith

/-- One-chart locality of the area-log coefficient. -/
theorem areaLog_re_conformal_one (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (W : ComplexFibreSmoothWeight 𝔛) (j : 𝔛.ι)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    (complexFibrePartitionHeatAreaLogIntegral 𝔛 P (W.conformalArea A 1)).re =
      (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_one W j hW
  exact areaLog_re_conformal_of_localizing P A W _ ψ hψ h1 h2

/-- Two-chart locality of the area-log coefficient. -/
theorem areaLog_re_conformal_two (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (W : ComplexFibreSmoothWeight 𝔛) {e₁ e₂ : 𝔛.ι}
    (hne : e₁ ≠ e₂)
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 e₁).source ∪
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    (complexFibrePartitionHeatAreaLogIntegral 𝔛 P (W.conformalArea A 1)).re =
      (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_two W hne hdis hW
  exact areaLog_re_conformal_of_localizing P A W _ ψ hψ h1 h2

end Generic

end ArithCoh.Jorgenson.JoLu.ScalarHeat
