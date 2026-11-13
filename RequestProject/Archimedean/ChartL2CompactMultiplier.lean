module

public import RequestProject.Archimedean.ChartL2Support
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication by the actual bounded coefficients on a compact chart carrier

Mathlib's existing MemLp multiplication and Lp norm estimate supply the
continuous operator. Compactness and continuity derive boundedness; the
coefficient is zero outside the specified compact set. Reciprocal coefficients
recover any L2 class supported there, without choosing a pointwise supported
representative. This local wrapper preserves the original pointwise operator
without importing the packaged Holder continuous-linear-map owner.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ArithCoh.Archimedean

theorem chartCompactCoefficient_memLp_top {K : Set ℂ} (hK : IsCompact K)
    {a : ℂ → ℂ} (ha : ContinuousOn a K) : MemLp (K.indicator a) ∞ volume := by
  have hi : Integrable (K.indicator a) (volume : Measure ℂ) :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (ha.integrableOn_compact hK)
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn ha).isBounded.subset_closedBall (0 : ℂ)
  apply memLp_top_of_bound hi.aestronglyMeasurable (max B 0)
  filter_upwards [] with z
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    have hb : ‖a z‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hB ⟨z, hz, rfl⟩
    exact hb.trans (le_max_left _ _)
  · rw [indicator_of_notMem hz, norm_zero]
    exact le_max_right _ _

def chartL2CompactMultiplier (K : Set ℂ) (hK : IsCompact K)
    (a : ℂ → ℂ) (ha : ContinuousOn a K) : ChartL2 →L[ℂ] ChartL2 := by
  let m : ChartL2 → ChartL2 := fun u =>
    ((Lp.memLp u).mul' (chartCompactCoefficient_memLp_top hK ha)).toLp
      (fun z => K.indicator a z * u z)
  have hm (u : ChartL2) :
      (m u : ℂ → ℂ) =ᵐ[volume] fun z => K.indicator a z * u z :=
    ((Lp.memLp u).mul' (chartCompactCoefficient_memLp_top hK ha)).coeFn_toLp
  let lm : ChartL2 →ₗ[ℂ] ChartL2 :=
    { toFun := m
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hm (f + g), hm f, hm g, Lp.coeFn_add f g,
          Lp.coeFn_add (m f) (m g)] with z h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        change m (c • f) = c • m f
        apply Lp.ext
        filter_upwards [hm (c • f), hm f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (m f)] with z h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
        simpa only [smul_eq_mul] using (mul_left_comm (K.indicator a z) c (f z)) }
  apply lm.mkContinuousOfExistsBound
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn ha).isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max B 0, ?_⟩
  intro u
  change ‖m u‖ ≤ max B 0 * ‖u‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hm u] with z hz
  rw [hz, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK]
    have hb : ‖a z‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hB ⟨z, hzK, rfl⟩
    exact hb.trans (le_max_left _ _)
  · rw [indicator_of_notMem hzK, norm_zero]
    exact le_max_right _ _

theorem coeFn_chartL2CompactMultiplier (K : Set ℂ) (hK : IsCompact K)
    (a : ℂ → ℂ) (ha : ContinuousOn a K) (u : ChartL2) :
    chartL2CompactMultiplier K hK a ha u =ᵐ[volume]
      fun z => K.indicator a z * u z := by
  exact ((Lp.memLp u).mul' (chartCompactCoefficient_memLp_top hK ha) :
    MemLp (fun z => K.indicator a z * u z) 2 volume).coeFn_toLp

theorem chartL2CompactMultiplier_supported (K : Set ℂ) (hK : IsCompact K)
    (a : ℂ → ℂ) (ha : ContinuousOn a K) (u : ChartL2) :
    ∀ᵐ z ∂volume, z ∉ K → chartL2CompactMultiplier K hK a ha u z = 0 := by
  filter_upwards [coeFn_chartL2CompactMultiplier K hK a ha u] with z hz
  intro hnot
  rw [hz, indicator_of_notMem hnot, zero_mul]

theorem chartL2CompactMultiplier_inv_recover (K : Set ℂ) (hK : IsCompact K)
    (a : ℂ → ℂ) (ha : ContinuousOn a K) (hne : ∀ z ∈ K, a z ≠ 0)
    (u : ChartL2) (hu : ∀ᵐ z ∂volume, z ∉ K → u z = 0) :
    chartL2CompactMultiplier K hK (fun z => (a z)⁻¹) (ha.inv₀ hne)
      (chartL2CompactMultiplier K hK a ha u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_chartL2CompactMultiplier K hK (fun z => (a z)⁻¹) (ha.inv₀ hne)
      (chartL2CompactMultiplier K hK a ha u),
    coeFn_chartL2CompactMultiplier K hK a ha u, hu] with z hi hm hs
  rw [hi, hm]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, indicator_of_mem hz, ← mul_assoc, inv_mul_cancel₀ (hne z hz), one_mul]
  · rw [indicator_of_notMem hz, zero_mul, hs hz]

end ArithCoh.Archimedean
