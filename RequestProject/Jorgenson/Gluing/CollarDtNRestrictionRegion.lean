module

public import RequestProject.Jorgenson.Gluing.CollarDtNOperatorNormalization

/-!
# Localizing the AtlasPort energies to a region of one chart (gluing route, B4b/B6)

For any line atlas, finite frame partition `P`, chart `j` and measurable region `R` of the chart
plane with `R ⊆ target j`, the **energy of a smooth section over `R`** is computed both
partition-wise and in the single chart `j`, **with no support hypothesis on the section and no
hypothesis on the partition**:

  `Σᵢ ∫ χᵢ · 1_{Rᵢ} · ρᵢ = ∫ 1_R ρⱼ`   (`region_partition_integral`),

where `Rᵢ = regionPull 𝔛 j R i` is `R` pulled back to chart `i` (the points of chart `i` lying in
chart `j` and mapping into `R`), `ρ` a density family transforming with `|T'|²` (the ∂̄ and `L²`
energy densities). The partition of unity is accounted for exactly: the truncated densities
`1_{Rᵢ} ρᵢ` again transform correctly and are supported in chart `j`, so
`complexFibreSupportedDensity_partition_integral` collapses them.

Consequences (`χᵢ ρᵢ ≥ 0`):

* `integral_region_dbarDensity_le`, `integral_region_scalarDensity_le`:
  `∫ 1_R ρⱼ ≤ complexFibreIntegratedDbarEnergy` (resp. `…ScalarEnergy`): **region energy ≤ total
  energy**;
* `integral_region_dbarDensity_eq`, `integral_region_scalarDensity_eq`: equality for sections whose
  coefficients vanish off the pulled-back regions (`hsupp`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set Filter Topology MeasureTheory
open ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

section Region

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)

/-- The region `R` of chart `j`, pulled back to chart `i`: the points of the transition source
`target i ∩ φᵢ(source j)` whose image in chart `j` lies in `R`. -/
def regionPull (j : 𝔛.ι) (R : Set ℂ) (i : 𝔛.ι) : Set ℂ :=
  ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)).source ∩
    ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) ⁻¹' R

variable {𝔛}

theorem regionPull_subset_target {j : 𝔛.ι} {R : Set ℂ} {i : 𝔛.ι} :
    regionPull 𝔛 j R i ⊆ (complexFibreLineFrameChart 𝔛 i).target := fun _ hz => hz.1.1

theorem regionPull_mono {j : 𝔛.ι} {R R' : Set ℂ} (h : R ⊆ R') (i : 𝔛.ι) :
    regionPull 𝔛 j R i ⊆ regionPull 𝔛 j R' i := fun _ hz => ⟨hz.1, h hz.2⟩

/-- In its own chart the pulled-back region is the region itself. -/
theorem regionPull_self {j : 𝔛.ι} {R : Set ℂ} (hR : R ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    regionPull 𝔛 j R j = R := by
  ext z
  constructor
  · rintro ⟨⟨hz, -⟩, h⟩
    simpa [(complexFibreLineFrameChart 𝔛 j).right_inv hz] using h
  · intro h
    have hz := hR h
    refine ⟨⟨hz, (complexFibreLineFrameChart 𝔛 j).map_target hz⟩, ?_⟩
    simpa [(complexFibreLineFrameChart 𝔛 j).right_inv hz] using h

theorem measurableSet_regionPull {j : 𝔛.ι} {R : Set ℂ} (hR : MeasurableSet R) (i : 𝔛.ι) :
    MeasurableSet (regionPull 𝔛 j R i) := by
  classical
  set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)
  have hs : MeasurableSet T.source := T.open_source.measurableSet
  have hm : Measurable (T.source.piecewise T (fun _ => (0 : ℂ))) :=
    T.continuousOn.measurable_piecewise continuousOn_const hs
  have e : regionPull 𝔛 j R i = T.source ∩ (T.source.piecewise T (fun _ => (0 : ℂ))) ⁻¹' R := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      change T.source.piecewise T (fun _ => (0 : ℂ)) z ∈ R
      rw [Set.piecewise_eq_of_mem _ _ _ h1]; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      change T.source.piecewise T (fun _ => (0 : ℂ)) z ∈ R at h2
      rwa [Set.piecewise_eq_of_mem _ _ _ h1] at h2
  rw [e]
  exact hs.inter (hm hR)

/-- **Partition collapse of a region energy.** For a density family `ρ` transforming with
`|T'|²` and vanishing off the chart targets, and a measurable region `R ⊆ target j`,
`Σᵢ ∫ χᵢ · 1_{Rᵢ} ρᵢ = ∫ 1_R ρⱼ`. No support hypothesis on `ρ`, none on the partition. -/
theorem region_partition_integral (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target) (ρ : 𝔛.ι → ℂ → ℝ)
    (hzero : ∀ i z, z ∉ (complexFibreLineFrameChart 𝔛 i).target → ρ i z = 0)
    (htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source →
      ρ i z = Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        ρ j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z))
    (hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      complexFibrePartitionChartWeight 𝔛 P i z * ρ i.val z)) :
    (∑ i : P.frames, ∫ z : ℂ, complexFibrePartitionChartWeight 𝔛 P i z *
        (regionPull 𝔛 j R i.val).indicator (ρ i.val) z) =
      ∫ z : ℂ, R.indicator (ρ j) z := by
  have h := partition_integral_real 𝔛 P j (fun i => (regionPull 𝔛 j R i).indicator (ρ i))
    (fun i z hz => indicator_of_notMem (fun h => hz (regionPull_subset_target h)) _)
    (fun i z hz hj => indicator_of_notMem (fun h => hj h.1.2) _)
    (fun i z hz => by
      dsimp only
      set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)
      have hTt : T z ∈ (complexFibreLineFrameChart 𝔛 j).target := (T.map_source hz).1
      have hiff : T z ∈ regionPull 𝔛 j R j ↔ z ∈ regionPull 𝔛 j R i := by
        constructor
        · rintro ⟨-, h2⟩
          refine ⟨hz, ?_⟩
          simpa [(complexFibreLineFrameChart 𝔛 j).right_inv hTt] using h2
        · rintro ⟨-, h2⟩
          refine ⟨⟨hTt, (complexFibreLineFrameChart 𝔛 j).map_target hTt⟩, ?_⟩
          simpa [(complexFibreLineFrameChart 𝔛 j).right_inv hTt] using h2
      by_cases hm : z ∈ regionPull 𝔛 j R i
      · rw [indicator_of_mem hm, indicator_of_mem (hiff.mpr hm)]
        exact htransport i z hz
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h => hm (hiff.mp h)), mul_zero])
    (fun i => by
      have e : (fun z => complexFibrePartitionChartWeight 𝔛 P i z *
          (regionPull 𝔛 j R i.val).indicator (ρ i.val) z) =
          (regionPull 𝔛 j R i.val).indicator
            (fun z => complexFibrePartitionChartWeight 𝔛 P i z * ρ i.val z) := by
        funext z
        by_cases hm : z ∈ regionPull 𝔛 j R i.val
        · simp [indicator_of_mem hm]
        · simp [indicator_of_notMem hm]
      rw [e]
      exact (hint i).indicator (measurableSet_regionPull hR _))
  rw [h]
  change ∫ z, (regionPull 𝔛 j R j).indicator (ρ j) z = _
  rw [regionPull_self hRt]

variable (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)

theorem region_dbarDensity_zero_off (i : 𝔛.ι) (z : ℂ)
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreLineDbarEnergyDensity 𝔛 H f i z = 0 := by
  classical
  simp [complexFibreLineDbarEnergyDensity, complexFibreOriginalLineDbarCoefficient, hz]

theorem region_scalarDensity_zero_off (i : 𝔛.ι) (z : ℂ)
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreLineScalarEnergyDensity 𝔛 A H f i z = 0 := by
  classical
  simp [complexFibreLineScalarEnergyDensity, complexFibreOriginalLineCoefficient, hz]

/-- The ∂̄-energy over the region `R` of chart `j`, partition-wise. -/
theorem region_dbar_partition (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    (∑ i : P.frames, ∫ z : ℂ, complexFibrePartitionChartWeight 𝔛 P i z *
        (regionPull 𝔛 j R i.val).indicator (complexFibreLineDbarEnergyDensity 𝔛 H f i.val) z) =
      ∫ z : ℂ, R.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j) z :=
  region_partition_integral P j hR hRt _ (region_dbarDensity_zero_off H f)
    (fun i z hz => complexFibreLineDbarEnergyDensity_transition 𝔛 H f i j hz)
    (fun i => complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H f i)

/-- The `L²` energy over the region `R` of chart `j`, partition-wise. -/
theorem region_scalar_partition (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    (∑ i : P.frames, ∫ z : ℂ, complexFibrePartitionChartWeight 𝔛 P i z *
        (regionPull 𝔛 j R i.val).indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f i.val) z) =
      ∫ z : ℂ, R.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j) z :=
  region_partition_integral P j hR hRt _ (region_scalarDensity_zero_off H A f)
    (fun i z hz => complexFibreLineScalarEnergyDensity_transition 𝔛 A H f i j hz)
    (fun i => complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H f i)

theorem sum_indicator_le {ρ : P.frames → ℂ → ℝ} (S : P.frames → Set ℂ)
    (hS : ∀ i, MeasurableSet (S i)) (hint : ∀ i, Integrable (ρ i)) (hnn : ∀ i z, 0 ≤ ρ i z) :
    (∑ i : P.frames, ∫ z : ℂ, (S i).indicator (ρ i) z) ≤ ∑ i : P.frames, ∫ z : ℂ, ρ i z := by
  refine Finset.sum_le_sum fun i _ => integral_mono ((hint i).indicator (hS i)) (hint i) ?_
  intro z
  by_cases h : z ∈ S i
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact hnn i z

/-- **Region ∂̄-energy ≤ total ∂̄-energy.** -/
theorem integral_region_dbarDensity_le (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ∫ z : ℂ, R.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j) z ≤
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  rw [← region_dbar_partition P H f j hR hRt]
  have e : ∀ i : P.frames, (fun z => complexFibrePartitionChartWeight 𝔛 P i z *
      (regionPull 𝔛 j R i.val).indicator (complexFibreLineDbarEnergyDensity 𝔛 H f i.val) z) =
      (regionPull 𝔛 j R i.val).indicator (complexFibreSupportedDbarEnergyDensity 𝔛 P H f i) := by
    intro i; funext z
    by_cases hm : z ∈ regionPull 𝔛 j R i.val
    · simp [indicator_of_mem hm, complexFibreSupportedDbarEnergyDensity]
    · simp [indicator_of_notMem hm]
  simp only [e]
  exact sum_indicator_le P _ (fun i => measurableSet_regionPull hR _)
    (complexFibreSupportedDbarEnergyDensity_integrable 𝔛 P H f)
    (complexFibreSupportedDbarEnergyDensity_nonneg 𝔛 P H f)

/-- **Region `L²` energy ≤ total `L²` energy.** -/
theorem integral_region_scalarDensity_le (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ∫ z : ℂ, R.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j) z ≤
      complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  rw [← region_scalar_partition P H A f j hR hRt]
  have e : ∀ i : P.frames, (fun z => complexFibrePartitionChartWeight 𝔛 P i z *
      (regionPull 𝔛 j R i.val).indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f i.val) z) =
      (regionPull 𝔛 j R i.val).indicator (complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i) := by
    intro i; funext z
    by_cases hm : z ∈ regionPull 𝔛 j R i.val
    · simp [indicator_of_mem hm, complexFibreSupportedScalarEnergyDensity]
    · simp [indicator_of_notMem hm]
  simp only [e]
  exact sum_indicator_le P _ (fun i => measurableSet_regionPull hR _)
    (complexFibreSupportedScalarEnergyDensity_integrable 𝔛 P A H f)
    (complexFibreSupportedScalarEnergyDensity_nonneg 𝔛 P A H f)

/-- **Equality for sections supported in the region**: if the ∂̄-coefficients vanish off the
pulled-back regions, the region ∂̄-energy is the total ∂̄-energy. -/
theorem integral_region_dbarDensity_eq (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target)
    (hsupp : ∀ i z, z ∉ regionPull 𝔛 j R i → complexFibreOriginalLineDbarCoefficient 𝔛 f i z = 0) :
    ∫ z : ℂ, R.indicator (complexFibreLineDbarEnergyDensity 𝔛 H f j) z =
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  rw [← region_dbar_partition P H f j hR hRt]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = complexFibreSupportedDbarEnergyDensity 𝔛 P H f i z
  by_cases hm : z ∈ regionPull 𝔛 j R i.val
  · simp [indicator_of_mem hm, complexFibreSupportedDbarEnergyDensity]
  · simp [indicator_of_notMem hm, complexFibreSupportedDbarEnergyDensity,
      complexFibreLineDbarEnergyDensity, hsupp i.val z hm]

/-- **Equality for sections supported in the region**, `L²` part. -/
theorem integral_region_scalarDensity_eq (j : 𝔛.ι) {R : Set ℂ} (hR : MeasurableSet R)
    (hRt : R ⊆ (complexFibreLineFrameChart 𝔛 j).target)
    (hsupp : ∀ i z, z ∉ regionPull 𝔛 j R i → complexFibreOriginalLineCoefficient 𝔛 f i z = 0) :
    ∫ z : ℂ, R.indicator (complexFibreLineScalarEnergyDensity 𝔛 A H f j) z =
      complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  rw [← region_scalar_partition P H A f j hR hRt]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ = complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z
  by_cases hm : z ∈ regionPull 𝔛 j R i.val
  · simp [indicator_of_mem hm, complexFibreSupportedScalarEnergyDensity]
  · simp [indicator_of_notMem hm, complexFibreSupportedScalarEnergyDensity,
      complexFibreLineScalarEnergyDensity, hsupp i.val z hm]

end Region

end ArithCoh.Jorgenson.Gluing.CollarDtN
