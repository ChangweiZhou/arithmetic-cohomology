module

public import RequestProject.Jorgenson.JoLu.ScalarExtIsoTrace
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusPlumbingLocality

/-!
# Scalar exterior isometry, part 4: equal outside energies and masses

**`outside_identity₀`** (abstract, scalar charts): for density families `Dc` (base) and `Df`
(scalar plumbing fibre) with the Jacobian law, agreeing on the metric exterior, at the first end
(`ρ₂ ≤ |u| < 1`) and at the second end through `w ↦ τ/w`, the base total minus the two cap-disk
integrals (radii `ρ₂`, `|τ|/ρ₁`) equals the fibre total minus the annulus integral. The two
totals are read with the scalar locality families `ZetaZeroGenus.baseFamily` and
`ZetaZeroGenus.fibreFamily` (whose exterior weights agree in chart coordinates,
`fibre_chartWeight_inl`), the neck weight `η(z) η(τ/z)` splits into the two ends.

Pointwise agreement of the scalar densities (unit line metric; flat-neck and matched capped
areas): `dbarDensity_ext₀`, `scalarDensity_ext₀` (metric exterior), `…_first₀`, `…_second₀`.

**`transfer_q_eq₀`**, **`transfer_m_eq₀`**: the energy fields of the scalar outside transfer.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar localDbar_mul_comp_of_hasDerivAt)
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.JoLu.ScalarForms

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarExtIso

theorem eta_tsupport : tsupport eta ⊆ closedBall (0 : ℂ) (7 / 8) :=
  closure_minimal (fun z hz => by
    simpa [mem_closedBall, dist_zero_right] using (norm_lt_of_eta_ne_zero hz).le) isClosed_closedBall

theorem eta_hasCompactSupport : HasCompactSupport eta :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) eta_tsupport

section Identity

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (Dc : S.ι → ℂ → ℝ) (Df : S.ι ⊕ Unit → ℂ → ℝ)
  (hDc : DensityLaw (CitedInputs.baseLineAtlas S hcharts A) Dc)
  (hDf : DensityLaw (plumbingLineAtlas B τ S hcharts hfirst hsecond A) Df)

include he₁ in
theorem eta_sub_first :
    tsupport eta ⊆ (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₁).target :=
  eta_tsupport.trans ((closedBall_subset_closedBall (show (7/8 : ℝ) ≤ 1 by norm_num)).trans
    (by change _ ⊆ (S.chart e₁).target; rw [he₁]; exact B.first_disk))

include he₂ in
theorem eta_sub_second :
    tsupport eta ⊆ (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₂).target :=
  eta_tsupport.trans ((closedBall_subset_closedBall (show (7/8 : ℝ) ≤ 1 by norm_num)).trans
    (by change _ ⊆ (S.chart e₂).target; rw [he₂]; exact B.second_disk))

/-- The neck weight of the fibre family read in the neck chart. -/
abbrev neckW₀ (z : ℂ) : ℝ :=
  (fibreFamily B τ S hcharts hfirst hsecond A (CitedInputs.basePartition S hcharts A)).chartWeight
    (Sum.inr ()) z

include h₁ h₁₂ h₂ in
theorem neckW₀_first {z : ℂ} (hz : ρ₂ < ‖z‖) :
    neckW₀ B τ S hcharts hfirst hsecond A z = eta z := by
  have ht := norm_pos_iff.mpr τ.nonzero
  rw [neckW₀, fibre_chartWeight_inr]
  by_cases hn : z ∈ (τ.neck : Set ℂ)
  · rw [indicator_of_mem hn]
    have hz0 : 0 < ‖z‖ := by linarith
    rw [eta_eq_one (z := τ.value / z) (by rw [norm_div, div_le_iff₀ hz0]; nlinarith), mul_one]
  · rw [indicator_of_notMem hn]
    have h1 : 1 ≤ ‖z‖ := by
      by_contra h
      exact hn ⟨by linarith, by linarith⟩
    exact (eta_eq_zero (by linarith)).symm

include h₁ h₁₂ h₂ in
theorem neckW₀_second {z : ℂ} (hz : z ∈ τ.neck) (hz1 : ‖z‖ ≤ ρ₁) :
    neckW₀ B τ S hcharts hfirst hsecond A z = eta (τ.value / z) := by
  rw [neckW₀, fibre_chartWeight_inr, indicator_of_mem hz, eta_eq_one (by linarith), one_mul]

include h₁ h₁₂ h₂ in
theorem neckW₀_ann {z : ℂ} (hz : z ∈ annRegion ρ₁ ρ₂) :
    neckW₀ B τ S hcharts hfirst hsecond A z = 1 := by
  have ht := norm_pos_iff.mpr τ.nonzero
  have hz1 : ρ₁ < ‖z‖ := hz.1
  have hz2 : ‖z‖ ≤ ρ₂ := hz.2
  have hn : z ∈ τ.neck := ⟨by linarith, by linarith⟩
  have hz0 : 0 < ‖z‖ := by linarith
  have hw : ‖τ.value / z‖ < 1 / 4 := by
    rw [norm_div, div_lt_iff₀ hz0]; linarith
  rw [neckW₀, fibre_chartWeight_inr, indicator_of_mem hn, eta_eq_one (by linarith),
    eta_eq_one (by linarith), mul_one]

include he₁ hDc in
theorem eta_first_integrable : Integrable fun z => eta z * Dc e₁ z := by
  have hc : Continuous fun z => eta z * Dc e₁ z :=
    chartSupportedRealProduct_continuous (Ω := ⟨_, (complexFibreLineFrameChart
      (CitedInputs.baseLineAtlas S hcharts A) e₁).open_target⟩) eta_continuous
      (eta_sub_first B S hcharts A e₁ he₁) (hDc.continuousOn e₁)
  exact hc.integrable_of_hasCompactSupport eta_hasCompactSupport.mul_right

include he₂ hDc in
theorem eta_second_integrable : Integrable fun z => eta z * Dc e₂ z := by
  have hc : Continuous fun z => eta z * Dc e₂ z :=
    chartSupportedRealProduct_continuous (Ω := ⟨_, (complexFibreLineFrameChart
      (CitedInputs.baseLineAtlas S hcharts A) e₂).open_target⟩) eta_continuous
      (eta_sub_second B S hcharts A e₂ he₂) (hDc.continuousOn e₂)
  exact hc.integrable_of_hasCompactSupport eta_hasCompactSupport.mul_right

include hDf in
theorem neckW₀_integrable :
    Integrable fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z := by
  set F := fibreFamily B τ S hcharts hfirst hsecond A (CitedInputs.basePartition S hcharts A)
  have hc : Continuous fun z => F.chartWeight (Sum.inr ()) z * Df (Sum.inr ()) z :=
    chartSupportedRealProduct_continuous (Ω := ⟨_, (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).open_target⟩)
      (F.chartWeight_continuous (Sum.inr ()))
      ((F.chartWeight_tsupport _).trans (F.chartCompact_subset _)) (hDf.continuousOn _)
  exact hc.integrable_of_hasCompactSupport (F.chartWeight_hasCompactSupport _).mul_right

theorem exterior_term₀
    (ha : ∀ c z, z ∈ metricExteriorCoords B S c → Df (Sum.inl c) z = Dc c z)
    (k : (CitedInputs.basePartition S hcharts A).frames) :
    (∫ z, (fibreFamily B τ S hcharts hfirst hsecond A (CitedInputs.basePartition S hcharts A)).chartWeight
        (Sum.inl k) z * Df (Sum.inl k.val) z) =
      ∫ z, (baseFamily B S hcharts A (CitedInputs.basePartition S hcharts A) e₁ e₂ he₁ he₂).chartWeight
        (Sum.inl k) z * Dc k.val z := by
  congr 1; funext z
  rw [← fibre_chartWeight_inl B τ S hcharts hfirst hsecond A _ e₁ e₂ he₁ he₂]
  by_cases hz : z ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inl k.val)).target
  · rw [ha k.val z ((mInl_target_iff B τ S hcharts hfirst hsecond A k.val z).1 hz)]
  · rw [ChartWeightFamily.chartWeight_of_not_mem
      (fibreFamily B τ S hcharts hfirst hsecond A (CitedInputs.basePartition S hcharts A))
      (k := Sum.inl k) (by exact hz), zero_mul, zero_mul]

include h₁ h₁₂ h₂ in
theorem neck_split₀ (hDf0 : ∀ i z, z ∉ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) i).target → Df i z = 0) (z : ℂ) :
    neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z -
        (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) z =
      {z : ℂ | ρ₂ < ‖z‖}.indicator
          (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) z +
        (endSet₂ τ ρ₁).indicator
          (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) z := by
  have ht := norm_pos_iff.mpr τ.nonzero
  by_cases hn : z ∈ τ.neck
  · by_cases ha : z ∈ annRegion ρ₁ ρ₂
    · have h1 : z ∉ {z : ℂ | ρ₂ < ‖z‖} := fun h => by
        have : ‖z‖ ≤ ρ₂ := ha.2; simp only [mem_setOf_eq] at h; linarith
      have h2 : z ∉ endSet₂ τ ρ₁ := fun h => by
        have h3 : ρ₁ < ‖z‖ := ha.1
        have h4 : ‖z‖ ≤ ρ₁ := h.2
        linarith
      rw [indicator_of_mem ha, indicator_of_notMem h1, indicator_of_notMem h2,
        neckW₀_ann B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ ha]
      ring
    · rw [indicator_of_notMem ha, sub_zero]
      by_cases h1 : ρ₂ < ‖z‖
      · have h2 : z ∉ endSet₂ τ ρ₁ := fun h => by linarith [h.2]
        rw [indicator_of_mem (show z ∈ {z : ℂ | ρ₂ < ‖z‖} from h1), indicator_of_notMem h2,
          add_zero]
      · have h2 : z ∈ endSet₂ τ ρ₁ := by
          refine ⟨hn.1, ?_⟩
          by_contra h
          exact ha ⟨lt_of_not_ge h, le_of_not_gt h1⟩
        rw [indicator_of_notMem (show z ∉ {z : ℂ | ρ₂ < ‖z‖} from h1), indicator_of_mem h2,
          zero_add]
  · have hD : Df (Sum.inr ()) z = 0 := hDf0 _ z (by rw [mInr_target]; exact hn)
    have hann : z ∉ annRegion ρ₁ ρ₂ := fun h => by
      have h3 : ρ₁ < ‖z‖ := h.1
      have h4 : ‖z‖ ≤ ρ₂ := h.2
      exact hn ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hann, hD, mul_zero, sub_zero]
    have e1 : {z : ℂ | ρ₂ < ‖z‖}.indicator
        (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) z = 0 := by
      by_cases h : z ∈ {z : ℂ | ρ₂ < ‖z‖}
      · rw [indicator_of_mem h, hD, mul_zero]
      · rw [indicator_of_notMem h]
    have e2 : (endSet₂ τ ρ₁).indicator
        (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) z = 0 := by
      by_cases h : z ∈ endSet₂ τ ρ₁
      · rw [indicator_of_mem h, hD, mul_zero]
      · rw [indicator_of_notMem h]
    rw [e1, e2, add_zero]

include h₁ h₁₂ h₂ hDc he₁ in
theorem neck_first_term₀ (hb : ∀ u : ℂ, ρ₂ ≤ ‖u‖ → ‖u‖ < 1 → Df (Sum.inr ()) u = Dc e₁ u) :
    ∫ z, {z : ℂ | ρ₂ < ‖z‖}.indicator
        (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) z =
      (∫ z, eta z * Dc e₁ z) - ∫ z, (ball (0 : ℂ) ρ₂).indicator (Dc e₁) z := by
  have hset : {z : ℂ | ρ₂ < ‖z‖} = (closedBall (0 : ℂ) ρ₂)ᶜ := by
    ext z; simp [not_le]
  have hpt : {z : ℂ | ρ₂ < ‖z‖}.indicator
      (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) =
      (closedBall (0 : ℂ) ρ₂)ᶜ.indicator (fun z => eta z * Dc e₁ z) := by
    rw [← hset]
    funext z
    by_cases h : z ∈ {z : ℂ | ρ₂ < ‖z‖}
    · rw [indicator_of_mem h, indicator_of_mem h,
        neckW₀_first B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ h]
      by_cases h1 : ‖z‖ < 1
      · rw [hb z (le_of_lt h) h1]
      · rw [eta_eq_zero (by linarith [le_of_not_gt h1]), zero_mul, zero_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hint := eta_first_integrable B S hcharts A e₁ he₁ Dc hDc
  have hρ : ∀ z ∈ ball (0 : ℂ) ρ₂, eta z = 1 := fun z hz => eta_eq_one (by
    have : ‖z‖ < ρ₂ := by simpa using hz
    linarith)
  rw [hpt, ← integral_compl_ball hint hρ, integral_indicator measurableSet_closedBall.compl,
    integral_indicator measurableSet_ball.compl]
  have h1 := integral_add_compl (μ := (volume : Measure ℂ)) (measurableSet_closedBall
    (x := (0 : ℂ)) (ε := ρ₂)) hint
  have h2 := integral_add_compl (μ := (volume : Measure ℂ)) (measurableSet_ball
    (x := (0 : ℂ)) (ε := ρ₂)) hint
  have h3 := integral_closedBall_eq_ball (fun z => eta z * Dc e₁ z) ρ₂
  rw [integral_indicator measurableSet_closedBall, integral_indicator measurableSet_ball] at h3
  linarith

include h₁ h₁₂ h₂ hDc he₂ in
theorem neck_second_term₀
    (hc : ∀ w : ℂ, ‖τ.value‖ / ρ₁ ≤ ‖w‖ → ‖w‖ < 1 →
      Dc e₂ w = swapJacobian τ w * Df (Sum.inr ()) (τ.value / w)) :
    ∫ z, (endSet₂ τ ρ₁).indicator
        (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) z =
      (∫ z, eta z * Dc e₂ z) - ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (Dc e₂) z := by
  have ht := norm_pos_iff.mpr τ.nonzero
  have hρ : 0 < ρ₁ := by linarith
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  rw [integral_indicator (endSet₂_measurable τ), ← image_capSet₂ τ h₁,
    integral_image_inv τ.value τ.nonzero (capSet₂_measurable τ) (fun w hw => norm_pos_iff.mp
      (lt_of_lt_of_le (div_pos ht hρ) hw.1))]
  have hpt : ∀ w ∈ capSet₂ τ ρ₁, Complex.normSq (τ.value / w ^ 2) *
      (neckW₀ B τ S hcharts hfirst hsecond A (τ.value / w) * Df (Sum.inr ()) (τ.value / w)) =
      eta w * Dc e₂ w := by
    intro w hw
    have hmem : τ.value / w ∈ endSet₂ τ ρ₁ := by
      rw [← image_capSet₂ τ h₁]; exact ⟨w, hw, rfl⟩
    have hn : τ.value / w ∈ τ.neck := div_mem_neck (by linarith [hw.1]) hw.2
    rw [neckW₀_second B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hn hmem.2,
      div_div_cancel₀ τ.nonzero, hc w hw.1 hw.2, Complex.normSq_eq_norm_sq, swapJacobian]
    ring
  rw [setIntegral_congr_fun (capSet₂_measurable τ) hpt]
  have hint := eta_second_integrable B S hcharts A e₂ he₂ Dc hDc
  have hball : ∀ z ∈ ball (0 : ℂ) (‖τ.value‖ / ρ₁), eta z = 1 := fun z hz => eta_eq_one (by
    have : ‖z‖ < ‖τ.value‖ / ρ₁ := by simpa using hz
    linarith)
  rw [← integral_compl_ball hint hball, ← integral_indicator (capSet₂_measurable τ)]
  congr 1; funext w
  by_cases h1 : ‖w‖ < 1
  · by_cases h2 : ‖τ.value‖ / ρ₁ ≤ ‖w‖
    · have hm : w ∈ capSet₂ τ ρ₁ := ⟨h2, h1⟩
      have hm' : w ∈ (ball (0 : ℂ) (‖τ.value‖ / ρ₁))ᶜ := by simpa using h2
      rw [indicator_of_mem hm, indicator_of_mem hm']
    · have hm : w ∉ capSet₂ τ ρ₁ := fun h => h2 h.1
      have hm' : w ∉ (ball (0 : ℂ) (‖τ.value‖ / ρ₁))ᶜ := by simpa using lt_of_not_ge h2
      rw [indicator_of_notMem hm, indicator_of_notMem hm']
  · have hm : w ∉ capSet₂ τ ρ₁ := fun h => h1 h.2
    rw [indicator_of_notMem hm]
    by_cases hm' : w ∈ (ball (0 : ℂ) (‖τ.value‖ / ρ₁))ᶜ
    · rw [indicator_of_mem hm', eta_eq_zero (by linarith [le_of_not_gt h1]), zero_mul]
    · rw [indicator_of_notMem hm']

include h₁ h₁₂ h₂ hDc hDf he₁ he₂ in
/-- **The scalar outside identity.** -/
theorem outside_identity₀
    (hDf0 : ∀ i z, z ∉ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) i).target → Df i z = 0)
    (ha : ∀ c z, z ∈ metricExteriorCoords B S c → Df (Sum.inl c) z = Dc c z)
    (hb : ∀ u : ℂ, ρ₂ ≤ ‖u‖ → ‖u‖ < 1 → Df (Sum.inr ()) u = Dc e₁ u)
    (hc : ∀ w : ℂ, ‖τ.value‖ / ρ₁ ≤ ‖w‖ → ‖w‖ < 1 →
      Dc e₂ w = swapJacobian τ w * Df (Sum.inr ()) (τ.value / w)) :
    (ChartWeightFamily.ofPartition _ (CitedInputs.basePartition S hcharts A)).familyIntegral Dc -
        ((∫ z, (ball (0 : ℂ) ρ₂).indicator (Dc e₁) z) +
          ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (Dc e₂) z) =
      (ChartWeightFamily.ofPartition _ (plumbingPartition B τ S hcharts hfirst hsecond A)).familyIntegral
          Df -
        ∫ z, (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) z := by
  rw [(ChartWeightFamily.ofPartition _ (CitedInputs.basePartition S hcharts A)).familyIntegral_eq
      (baseFamily B S hcharts A (CitedInputs.basePartition S hcharts A) e₁ e₂ he₁ he₂) hDc,
    (ChartWeightFamily.ofPartition _ (plumbingPartition B τ S hcharts hfirst hsecond A)).familyIntegral_eq
      (fibreFamily B τ S hcharts hfirst hsecond A (CitedInputs.basePartition S hcharts A)) hDf,
    baseFamily_integral, fibreFamily_integral]
  rw [Finset.sum_congr rfl fun k _ => exterior_term₀ B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂
    Dc Df ha k]
  simp only [base_chartWeight_first, base_chartWeight_second]
  have hN := neckW₀_integrable B τ S hcharts hfirst hsecond A Df hDf
  have hann : (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) =
      (annRegion ρ₁ ρ₂).indicator
        (fun z => neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) := by
    funext z
    by_cases h : z ∈ annRegion ρ₁ ρ₂
    · rw [indicator_of_mem h, indicator_of_mem h,
        neckW₀_ann B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ h, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hmeasAnn : MeasurableSet (annRegion ρ₁ ρ₂) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hU₁ : MeasurableSet {z : ℂ | ρ₂ < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have hsplit := integral_congr_ae (μ := (volume : Measure ℂ))
    (Eventually.of_forall (neck_split₀ B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ Df hDf0))
  rw [integral_sub hN (by rw [hann]; exact hN.indicator hmeasAnn),
    integral_add (hN.indicator hU₁) (hN.indicator (endSet₂_measurable τ)),
    neck_first_term₀ B τ S hcharts hfirst hsecond A e₁ he₁ h₁ h₁₂ h₂ Dc Df hDc hb,
    neck_second_term₀ B τ S hcharts hfirst hsecond A e₂ he₂ h₁ h₁₂ h₂ Dc Df hDc hc] at hsplit
  change (∫ z, neckW₀ B τ S hcharts hfirst hsecond A z * Df (Sum.inr ()) z) -
    ∫ z, (annRegion ρ₁ ρ₂).indicator (Df (Sum.inr ())) z = _ at hsplit
  linarith

end Identity

/-! ### The areas -/

section Areas

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)

theorem flatW_inl_zero (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart (Sum.inl c) z = 0 := by
  have ht := (mInl_target_iff B τ S hcharts hfirst hsecond A c z).2 hz
  rw [ComplexFibreSmoothWeight.chart_of_mem _ _ ht]
  change chartExtend (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())
    (fibreFlatChartFn B τ hfirst hsecond A)
    ((complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inl c)).symm z) = 0
  rw [mInl_symm B τ S hcharts hfirst hsecond A c hz]
  set x : B.metricExterior := ⟨(S.chart c).symm z, hz.2⟩
  by_cases hs : metricExteriorInclusion B τ x ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).source
  · rw [chartExtend_of_mem _ _ hs]
    have hs' := hs
    rw [fibChart_inr, OpenPartialHomeomorph.lift_openEmbedding_source] at hs'
    obtain ⟨z', -, hz'⟩ := hs'
    rw [← hz', mInr_apply]
    apply flatNeckLogRatio_eq_zero_of_not_mem
    have hb := (mEI_neck_iff B τ z' x).1 hz'.symm
    intro hann
    rcases hb with hb | hb
    · have hzt : (z' : ℂ) ∈ B.first.target :=
        B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z'.2.2.le)
      have hsrc : (x : X) ∈ B.first.source := by rw [hb]; exact B.first.map_target hzt
      have h1 := ArithCoh.Jorgenson.Degeneration.Plumbing.metricExterior_first_norm B x hsrc
      rw [hb, B.first.right_inv hzt] at h1
      linarith [hann.2]
    · have hw1 := inverse_coordinate_lt_one τ z'
      have hzt : τ.value / (z' : ℂ) ∈ B.second.target :=
        B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
      have hsrc : (x : X) ∈ B.second.source := by rw [hb]; exact B.second.map_target hzt
      have h1 := ArithCoh.Jorgenson.Degeneration.Plumbing.metricExterior_second_norm B x hsrc
      rw [hb, B.second.right_inv hzt] at h1
      have hz0 : (z' : ℂ) ≠ 0 := Plumbing.neck_ne_zero τ z'
      have hzn : 0 < ‖(z' : ℂ)‖ := norm_pos_iff.mpr hz0
      rw [norm_div] at h1
      have : ‖(z' : ℂ)‖ < 2 * ‖τ.value‖ := by
        rw [lt_div_iff₀ hzn] at h1; linarith
      linarith [hann.1]
  · exact chartExtend_of_not_mem _ _ hs

theorem fibArea_inl (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (flatScalarArea B τ S hcharts hfirst hsecond A).weight (Sum.inl c) z =
      A.weight ⟨S.chart c, hcharts c⟩ z := by
  change Real.exp (1 * (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart (Sum.inl c) z) *
    A.weight ⟨S.chart c, hcharts c⟩ z = _
  rw [flatW_inl_zero B τ S hcharts hfirst hsecond A c hz, mul_zero, Real.exp_zero, one_mul]

theorem fibArea_neck {z : ℂ} (hz : z ∈ τ.neck) :
    (flatScalarArea B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) z =
      flatNeckDensity τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) z := by
  change Real.exp (1 * (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart (Sum.inr ()) z) *
    neckDensity τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) z = _
  rw [flatNeckWeightScalar_chart, one_mul]
  exact exp_flatNeckLogRatio_mul τ _ _ hz
    (baseMetric_marked_pos A hfirst B.first_disk z (neck_mem_ball hz))
    (baseMetric_marked_pos A hsecond B.second_disk _ (neck_mem_ball (neckSwap_mem τ hz)))

theorem capW_ext_zero (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart c z = 0 := by
  rw [ComplexFibreSmoothWeight.chart_of_mem _ _ hz.1]
  change chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₁ _ ((S.chart c).symm z) +
    chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₂ _ ((S.chart c).symm z) = 0
  have hm := hz.2
  have k1 : chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₁
      (matchedCapChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
      ((S.chart c).symm z) = 0 := by
    by_cases hs : (S.chart c).symm z ∈ (S.chart e₁).source
    · rw [chartExtend_of_mem _ _ hs]
      apply matchedCapChartFn_eq_zero_of_half_le
      have := ExteriorTransfer.metricExterior_first_norm B hm (he₁ ▸ hs)
      change (1 / 2 : ℝ) ≤ ‖S.chart e₁ ((S.chart c).symm z)‖
      rw [he₁]; exact this.le
    · exact chartExtend_of_not_mem _ _ hs
  have k2 : chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₂
      (matchedCapChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
      ((S.chart c).symm z) = 0 := by
    by_cases hs : (S.chart c).symm z ∈ (S.chart e₂).source
    · rw [chartExtend_of_mem _ _ hs]
      apply matchedCapChartFn_eq_zero_of_half_le
      have := ExteriorTransfer.metricExterior_second_norm B hm (he₂ ▸ hs)
      change (1 / 2 : ℝ) ≤ ‖S.chart e₂ ((S.chart c).symm z)‖
      rw [he₂]; exact this.le
    · exact chartExtend_of_not_mem _ _ hs
  rw [k1, k2, add_zero]

theorem capArea_ext (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight c z =
      A.weight ⟨S.chart c, hcharts c⟩ z := by
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart c z) *
    A.weight ⟨S.chart c, hcharts c⟩ z = _
  rw [capW_ext_zero B S hcharts A e₁ e₂ he₁ he₂ L c hz, mul_zero, Real.exp_zero, one_mul]

theorem capArea_first {z : ℂ} (hz : ‖z‖ < 1) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z =
      DirichletCancel.matchedCappedDensity (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L) z := by
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ z) *
    A.weight ⟨S.chart e₁, hcharts e₁⟩ z = _
  rw [matchedCappedBaseWeightScalar_chart_first, one_mul,
    exp_matchedCapChartFn_mul _ (capRadius_pos L) hz'
      (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁) z hz')]

theorem capArea_second {z : ℂ} (hz : ‖z‖ < 1) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z =
      DirichletCancel.matchedCappedDensity (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L) z := by
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ z) *
    A.weight ⟨S.chart e₂, hcharts e₂⟩ z = _
  rw [matchedCappedBaseWeightScalar_chart_second, one_mul,
    exp_matchedCapChartFn_mul _ (capRadius_pos L) hz'
      (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂) z hz')]

theorem sq_le_of_sqrt_two_lt {L : ℝ} {z : ℂ} (h : Real.sqrt 2 * capRadius L < ‖z‖) :
    2 * capRadius L ^ 2 ≤ ‖z‖ ^ 2 := by
  have hδ := capRadius_pos L
  have hs : (Real.sqrt 2 * capRadius L) ^ 2 = 2 * capRadius L ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [mul_pos (Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)) hδ]

theorem first_area_eq {z : ℂ} (hτ : 4 * ‖τ.value‖ ≤ ‖z‖) (hδ : Real.sqrt 2 * capRadius L < ‖z‖)
    (hz1 : ‖z‖ < 1) :
    (flatScalarArea B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) z =
      (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z := by
  rw [fibArea_neck B τ S hcharts hfirst hsecond A (mem_neck_of_collar τ hτ hz1),
    capArea_first B S hcharts A e₁ e₂ he₁ he₂ L hz1]
  refine DirichletCancel.flatNeckDensity_eq_matchedCappedDensity τ (capRadius_pos L) ?_ hτ
    (sq_le_of_sqrt_two_lt hδ)
  rw [baseIndex_eq he₁ (hcharts e₁) hfirst]

theorem second_area_eq {w : ℂ} (hτ : 4 * ‖τ.value‖ ≤ ‖w‖) (hδ : Real.sqrt 2 * capRadius L < ‖w‖)
    (hw1 : ‖w‖ < 1) :
    (flatScalarArea B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) (τ.value / w) *
        swapJacobian τ w =
      (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ w := by
  have hm : τ.value / w ∈ τ.neck := neckSwap_mem τ (mem_neck_of_collar τ hτ hw1)
  rw [fibArea_neck B τ S hcharts hfirst hsecond A hm,
    capArea_second B S hcharts A e₁ e₂ he₁ he₂ L hw1]
  have := flatNeckDensity_swap_mul_eq_matchedCappedDensity τ (A.weight ⟨B.first, hfirst⟩)
    (A.weight ⟨B.second, hsecond⟩) (capRadius_pos L) hτ (sq_le_of_sqrt_two_lt hδ)
  rw [baseIndex_eq he₂ (hcharts e₂) hsecond]
  exact this

end Areas

/-! ### The densities -/

section Densities

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (f : FSec B S hcharts hfirst hsecond A (τ := τ)) (K₁ K₂ : TransferCutoff τ)

theorem coeff_ev_ext₀ (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    complexFibreOriginalLineCoefficient (plumbingLineAtlas B τ S hcharts hfirst hsecond A) f
        (Sum.inl c) =ᶠ[𝓝 z]
      complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) c := by
  filter_upwards [(metricExteriorCoords_isOpen B S c).mem_nhds hz] with w hw
  rw [coeff_tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ K₂ c hw.1,
    tFn_chart_ext B S hcharts hfirst hsecond A f K₁ K₂ c hw]

theorem dbarDensity_ext₀ (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    complexFibreLineDbarEnergyDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f (Sum.inl c) z =
      complexFibreLineDbarEnergyDensity (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.baseUnitMetric S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) c z := by
  have ht := (mInl_target_iff B τ S hcharts hfirst hsecond A c z).2 hz
  unfold complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_eq_of_ev (𝔛 := plumbingLineAtlas B τ S hcharts hfirst hsecond A)
    (𝔜 := CitedInputs.baseLineAtlas S hcharts A) f _ (Sum.inl c) c ht hz.1
    (coeff_ev_ext₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ K₂ c hz)]
  rfl

theorem scalarDensity_ext₀ (c : S.ι) {z : ℂ} (hz : z ∈ metricExteriorCoords B S c) :
    complexFibreLineScalarEnergyDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (flatScalarArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f (Sum.inl c) z =
      complexFibreLineScalarEnergyDensity (CitedInputs.baseLineAtlas S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ K₂ f) c z := by
  unfold complexFibreLineScalarEnergyDensity
  rw [(coeff_ev_ext₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ K₂ c hz).eq_of_nhds,
    fibArea_inl B τ S hcharts hfirst hsecond A c hz, capArea_ext B S hcharts A e₁ e₂ he₁ he₂ L c hz]
  rfl

theorem coeff_ev_first₀ {u : ℂ} (hu : ρ₂ ≤ ‖u‖) (hu1 : ‖u‖ < 1) :
    complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂) K₂ f) e₁ =ᶠ[𝓝 u]
      nC B S hcharts hfirst hsecond A f := by
  obtain ⟨m1, m2, m3, hρ₁⟩ := mid_props τ h₁ h₁₂ h₂
  have hopen : IsOpen {v : ℂ | (ρ₁ + ρ₂) / 2 < ‖v‖ ∧ ‖v‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hopen.mem_nhds (show u ∈ {v : ℂ | (ρ₁ + ρ₂) / 2 < ‖v‖ ∧ ‖v‖ < 1} from
    ⟨by linarith, hu1⟩)] with v hv
  rw [coeff_tSec_first B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f _ K₂ hv.2, sC₁,
    firstCut_one τ h₁ h₁₂ h₂ hv.1.le]
  simp

theorem dbarDensity_first₀ {u : ℂ} (hu : ρ₂ ≤ ‖u‖) (hu1 : ‖u‖ < 1) :
    complexFibreLineDbarEnergyDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f (Sum.inr ()) u =
      complexFibreLineDbarEnergyDensity (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.baseUnitMetric S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂) K₂ f) e₁ u := by
  have hn : u ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).target := by
    rw [mInr_target]; exact neck_of_first h₁ h₁₂ hu hu1
  unfold complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_eq_of_ev (𝔛 := plumbingLineAtlas B τ S hcharts hfirst hsecond A)
    (𝔜 := CitedInputs.baseLineAtlas S hcharts A) f _ (Sum.inr ()) e₁ hn
    (first_target B S e₁ he₁ hu1)
    (coeff_ev_first₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ f K₂ hu hu1).symm]
  rfl

theorem scalarDensity_first₀ (k₁ : Real.sqrt 2 * capRadius L < ρ₂) {u : ℂ} (hu : ρ₂ ≤ ‖u‖)
    (hu1 : ‖u‖ < 1) :
    complexFibreLineScalarEnergyDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (flatScalarArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f (Sum.inr ()) u =
      complexFibreLineScalarEnergyDensity (CitedInputs.baseLineAtlas S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂) K₂ f) e₁ u := by
  unfold complexFibreLineScalarEnergyDensity
  rw [(coeff_ev_first₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ f K₂ hu hu1).eq_of_nhds,
    first_area_eq B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L (by linarith) (by linarith) hu1]
  rfl

theorem coeff_ev_second₀ {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    complexFibreOriginalLineCoefficient (CitedInputs.baseLineAtlas S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ =ᶠ[𝓝 w]
      fun v => nC B S hcharts hfirst hsecond A f (τ.value / v) := by
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have hopen : IsOpen {v : ℂ | ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖v‖ ∧ ‖v‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hopen.mem_nhds (show w ∈ {v : ℂ | ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖v‖ ∧
    ‖v‖ < 1} from ⟨by linarith, hw1⟩)] with v hv
  rw [coeff_tSec_second B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f K₁ _ hv.2, sC₂,
    secondCut_one τ h₁ h₁₂ h₂ hv.1.le]
  simp

include h₁ h₁₂ h₂ in
theorem localDbar_second₀ {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    localDbar (fun v => nC B S hcharts hfirst hsecond A f (τ.value / v)) w =
      localDbar (nC B S hcharts hfirst hsecond A f) (τ.value / w) * star (-(τ.value / w ^ 2)) := by
  obtain ⟨hw0, hn, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  have hT : HasDerivAt (fun v : ℂ => τ.value / v) (-(τ.value / w ^ 2)) w := by
    have := (hasDerivAt_inv hw0).const_mul τ.value
    simpa [div_eq_mul_inv, mul_neg] using this
  have hF : DifferentiableAt ℝ (nC B S hcharts hfirst hsecond A f) (τ.value / w) :=
    ((nC_contDiffOn B S hcharts hfirst hsecond A f).contDiffAt
      (τ.neck.isOpen.mem_nhds hn)).differentiableAt (by simp)
  have h := localDbar_mul_comp_of_hasDerivAt hF hT (hasDerivAt_const w (1 : ℂ))
  simp only [one_mul] at h
  exact h

theorem dbarDensity_second₀ {w : ℂ} (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    complexFibreLineDbarEnergyDensity (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.baseUnitMetric S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ w =
      swapJacobian τ w *
        complexFibreLineDbarEnergyDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f (Sum.inr ()) (τ.value / w) := by
  obtain ⟨hw0, hn, -⟩ := second_facts h₁ h₁₂ h₂ hw hw1
  have hnt : τ.value / w ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).target := by
    rw [mInr_target]; exact hn
  unfold complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_eq_localDbar (𝔛 := CitedInputs.baseLineAtlas S hcharts A) _ e₂
    (second_target B S e₂ he₂ hw1),
    localDbar_congr_ev (coeff_ev_second₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ f K₁
      hw hw1),
    localDbar_second₀ B S hcharts hfirst hsecond A h₁ h₁₂ h₂ f hw hw1,
    dbarCoeff_eq_localDbar f (Sum.inr ()) hnt]
  change (1 : ℝ) * _ = _ * ((1 : ℝ) * _)
  rw [Complex.normSq_mul, show star (-(τ.value / w ^ 2)) = (starRingEnd ℂ) (-(τ.value / w ^ 2)) from
    rfl, Complex.normSq_conj, Complex.normSq_neg, Complex.normSq_eq_norm_sq (τ.value / w ^ 2),
    swapJacobian]
  ring

theorem scalarDensity_second₀ (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁) {w : ℂ}
    (hw : ‖τ.value‖ / ρ₁ ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    complexFibreLineScalarEnergyDensity (CitedInputs.baseLineAtlas S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
        (tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂ w =
      swapJacobian τ w *
        complexFibreLineScalarEnergyDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (flatScalarArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f (Sum.inr ()) (τ.value / w) := by
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have hρ₁ := (mid_props τ h₁ h₁₂ h₂).2.2.2
  have ht := norm_pos_iff.mpr τ.nonzero
  have h4 : 4 * ‖τ.value‖ ≤ ‖w‖ := by
    have : 4 * ‖τ.value‖ < ‖τ.value‖ / ρ₁ := by
      rw [lt_div_iff₀ hρ₁]; nlinarith
    linarith
  unfold complexFibreLineScalarEnergyDensity
  rw [(coeff_ev_second₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ f K₁ hw hw1).eq_of_nhds,
    ← second_area_eq B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h4 (by linarith) hw1]
  change _ * ((1 : ℝ) * _) = _ * (_ * ((1 : ℝ) * _))
  ring

end Densities

/-! ### `q_eq`, `m_eq` -/

section QM

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁)

include k₁ k₂ in
set_option maxHeartbeats 1000000 in
/-- **`q_eq`**: equal outside ∂̄-energies. -/
theorem transfer_q_eq₀ (f : FibES B S hcharts hfirst hsecond A (τ := τ)) :
    complexFibreIntegratedDbarEnergy _ (CitedInputs.basePartition S hcharts A)
        (CitedInputs.baseUnitMetric S hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _
          (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) -
      ((∫ z, (ball (0 : ℂ) ρ₂).indicator (complexFibreLineDbarEnergyDensity _
          (CitedInputs.baseUnitMetric S hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) e₁) z) +
        ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (complexFibreLineDbarEnergyDensity _
          (CitedInputs.baseUnitMetric S hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) e₂) z) =
    complexFibreIntegratedDbarEnergy _ (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  rw [equiv_tLin]
  set g := tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂)
    (secondCut τ h₁ h₁₂ h₂) (complexFibreLineEnergySectionEquiv _ _ _ _ f)
  set f' := complexFibreLineEnergySectionEquiv _ _ _ _ f
  exact outside_identity₀ B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂
    (complexFibreLineDbarEnergyDensity _ (CitedInputs.baseUnitMetric S hcharts A) g)
    (complexFibreLineDbarEnergyDensity _ (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f')
    (dbarDensityLaw _ _ g) (dbarDensityLaw _ _ f')
    (fun i z hz => region_dbarDensity_zero_off _ f' i z hz)
    (fun c z hz => dbarDensity_ext₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ f' _ _ c hz)
    (fun u hu hu1 => dbarDensity_first₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ f' _
      hu hu1)
    (fun w hw hw1 => dbarDensity_second₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂ f' _
      hw hw1)

include k₁ k₂ in
set_option maxHeartbeats 1000000 in
/-- **`m_eq`**: equal outside masses. -/
theorem transfer_m_eq₀ (f : FibES B S hcharts hfirst hsecond A (τ := τ)) :
    complexFibreIntegratedScalarEnergy _ (CitedInputs.basePartition S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _
          (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) -
      ((∫ z, (ball (0 : ℂ) ρ₂).indicator (complexFibreLineScalarEnergyDensity _
          (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) e₁) z) +
        ∫ z, (ball (0 : ℂ) (‖τ.value‖ / ρ₁)).indicator (complexFibreLineScalarEnergyDensity _
          (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
          (complexFibreLineEnergySectionEquiv _ _ _ _
            (extE₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f)) e₂) z) =
    complexFibreIntegratedScalarEnergy _ (plumbingPartition B τ S hcharts hfirst hsecond A)
        (flatScalarArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) -
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatScalarArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ f) (Sum.inr ())) z := by
  rw [equiv_tLin]
  set g := tSec B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ (firstCut τ h₁ h₁₂ h₂)
    (secondCut τ h₁ h₁₂ h₂) (complexFibreLineEnergySectionEquiv _ _ _ _ f)
  set f' := complexFibreLineEnergySectionEquiv _ _ _ _ f
  exact outside_identity₀ B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ h₁ h₁₂ h₂
    (complexFibreLineScalarEnergyDensity _ (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A) g)
    (complexFibreLineScalarEnergyDensity _ (flatScalarArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A) f')
    (scalarDensityLaw _ _ _ g) (scalarDensityLaw _ _ _ f')
    (fun i z hz => region_scalarDensity_zero_off _ _ f' i z hz)
    (fun c z hz => scalarDensity_ext₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L f' _ _ c hz)
    (fun u hu hu1 => scalarDensity_first₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ f'
      _ k₁ hu hu1)
    (fun w hw hw1 => scalarDensity_second₀ B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂
      f' _ k₂ hw hw1)

end QM

end ArithCoh.Jorgenson.JoLu.ScalarExtIso
