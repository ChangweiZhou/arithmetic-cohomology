module

public import RequestProject.Archimedean.ChartL2Support
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication by the actual bounded coefficients on a compact chart carrier

Mathlib's existing L-infinity/L2 Holder map supplies the continuous operator.
Compactness and continuity derive boundedness; the coefficient is zero outside
the specified compact set. Reciprocal coefficients recover any L2 class
supported there, without choosing a pointwise supported representative.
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
    (a : ℂ → ℂ) (ha : ContinuousOn a K) : ChartL2 →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((chartCompactCoefficient_memLp_top hK ha).toLp (K.indicator a))

theorem coeFn_chartL2CompactMultiplier (K : Set ℂ) (hK : IsCompact K)
    (a : ℂ → ℂ) (ha : ContinuousOn a K) (u : ChartL2) :
    chartL2CompactMultiplier K hK a ha u =ᵐ[volume]
      fun z => K.indicator a z * u z := by
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((chartCompactCoefficient_memLp_top hK ha).toLp (K.indicator a)) u
  filter_upwards [hh, (chartCompactCoefficient_memLp_top hK ha).coeFn_toLp] with z hz ha'
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2
    ((chartCompactCoefficient_memLp_top hK ha).toLp (K.indicator a)) u) z = _
  rw [hz, ha']
  rfl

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
