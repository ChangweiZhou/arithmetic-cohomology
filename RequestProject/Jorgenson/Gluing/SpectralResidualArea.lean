module

public import RequestProject.Jorgenson.Gluing.SpectralInputsAtlas

/-!
# Spectral residuals, part 1: positive area (gluing route, T4 residual 2)

* `complexFibrePartitionHeatAreaIntegral_re_eq`: the real part of the AtlasPort area integral is
  `Σᵢ ∫ χᵢ Aᵢ dz` (real integrands, `χᵢ` the chart weights of the partition of unity);
* **`complexFibrePartitionHeatAreaIntegral_re_pos`**: on a nonempty surface the area is
  positive: every summand is `≥ 0` (`χᵢ ≥ 0`, `Aᵢ > 0` on the chart target, `χᵢ = 0` off it),
  and at a point `p` some `χᵢ(p) > 0` (`Σᵢ χᵢ = 1`), so the continuous, compactly supported,
  nonnegative integrand `χᵢ Aᵢ` is positive at `φᵢ(p)` and its integral is positive;
* `atlas_infinite_index`: hence the AtlasPort resolvent basis index is infinite
  (`atlas_infinite_index_of_area_pos`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology
open Set MeasureTheory Filter
open ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)

/-- The real chart integrand `χᵢ Aᵢ` of the area. -/
def areaIntegrand (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight 𝔛 P i z * A.weight i.val z

theorem areaIntegrand_nonneg (i : P.frames) (z : ℂ) : 0 ≤ areaIntegrand 𝔛 P A i z := by
  classical
  unfold areaIntegrand
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg 𝔛 P i z)
      (A.positive i.val z hz).le
  · have : complexFibrePartitionChartWeight 𝔛 P i z = 0 := by
      unfold complexFibrePartitionChartWeight; exact if_neg hz
    rw [this, zero_mul]

theorem areaIntegrand_continuous (i : P.frames) : Continuous (areaIntegrand 𝔛 P A i) :=
  chartSupportedRealProduct_continuous (Ω := complexFibreLineFrameTarget 𝔛 i.val)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i)) (A.smooth i.val).continuousOn

theorem areaIntegrand_hasCompactSupport (i : P.frames) :
    HasCompactSupport (areaIntegrand 𝔛 P A i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).mul_right

/-- The real part of the area integral is the sum of the real chart integrals. -/
theorem complexFibrePartitionHeatAreaIntegral_re_eq :
    (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re =
      ∑ i : P.frames, ∫ z : ℂ, areaIntegrand 𝔛 P A i z := by
  unfold complexFibrePartitionHeatAreaIntegral
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun z : ℂ => complexFibrePartitionComplexWeightTest 𝔛 P i z *
      (A.weight i.val z : ℂ)) = fun z => ((areaIntegrand 𝔛 P A i z : ℝ) : ℂ) := by
    funext z
    change ((complexFibrePartitionChartWeight 𝔛 P i z : ℝ) : ℂ) * _ = _
    simp only [areaIntegrand, Complex.ofReal_mul]
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-- **The AtlasPort area of a nonempty surface is positive.** -/
theorem complexFibrePartitionHeatAreaIntegral_re_pos [Nonempty 𝔐] :
    0 < (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty 𝔐)
  have hsum := P.sum_one p
  obtain ⟨i, hi⟩ : ∃ i : P.frames, 0 < P.weight i p := by
    by_contra h
    push_neg at h
    have : ∑ i, P.weight i p ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  have hps : p ∈ (complexFibreLineFrameChart 𝔛 i.val).source :=
    P.support i (subset_tsupport _ (Function.mem_support.mpr hi.ne'))
  set z₀ := complexFibreLineFrameChart 𝔛 i.val p
  have hz₀ : z₀ ∈ (complexFibreLineFrameChart 𝔛 i.val).target :=
    (complexFibreLineFrameChart 𝔛 i.val).map_source hps
  have hval : 0 < areaIntegrand 𝔛 P A i z₀ := by
    unfold areaIntegrand
    rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz₀,
      (complexFibreLineFrameChart 𝔛 i.val).left_inv hps]
    exact mul_pos hi (A.positive i.val z₀ hz₀)
  have hpos : 0 < ∫ z : ℂ, areaIntegrand 𝔛 P A i z :=
    (areaIntegrand_continuous 𝔛 P A i).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (areaIntegrand_hasCompactSupport 𝔛 P A i) (fun z => areaIntegrand_nonneg 𝔛 P A i z)
      hval.ne'
  rw [complexFibrePartitionHeatAreaIntegral_re_eq]
  calc (0 : ℝ) < ∫ z : ℂ, areaIntegrand 𝔛 P A i z := hpos
    _ ≤ ∑ k : P.frames, ∫ z : ℂ, areaIntegrand 𝔛 P A k z :=
      Finset.single_le_sum (f := fun k : P.frames => ∫ z : ℂ, areaIntegrand 𝔛 P A k z)
        (fun k _ => integral_nonneg fun z => areaIntegrand_nonneg 𝔛 P A k z) (Finset.mem_univ i)

/-- **`Infinite I` on every nonempty AtlasPort surface.** -/
theorem atlas_infinite_index [Nonempty 𝔐] (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    Infinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) :=
  atlas_infinite_index_of_area_pos 𝔛 P A H (complexFibrePartitionHeatAreaIntegral_re_pos 𝔛 P A)

end ArithCoh.Jorgenson.Gluing.SpectralInputs
