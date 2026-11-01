module

public import RequestProject.Jorgenson.Gluing.FlatNeckMetric
public import RequestProject.Jorgenson.Surface.HodgeStarStep
public import RequestProject.Jorgenson.Surface.AtlasIndependencePartition

/-!
# Pair Polyakov: locality of the anomaly and the C4 gate (gluing route, G0 item 4)

See `docs/Jorgenson/DESIGN_SPIKE_C3C4.md`, §2.1 and §6 item 4.

## (a) Locality of `spinLocal`

`SpinPolyakov.spinLocal P A W = ∫ΦK dµ - ¼∑ᵢ∫Φᵢρᵢ Δ_eucl Φᵢ` is a sum over the frames of the
partition `P`. Two steps make it local:

1. **Localized partitions.** For a family of smooth bumps `ψⱼ` (`j ∈ J`) supported in the chart
   sources, `localizedPartition P J ψ` has weights `[k ∈ J]ψₖ + (1 - ∑ⱼψⱼ)·ρₖ`. If `∑ⱼψⱼ = 1`
   wherever `Φ ≠ 0`, and `ψⱼ = 1` wherever `Φ ≠ 0` in the source of `j`, then
   `spinLocal (localizedPartition …) A W = ∑_{j∈J} chartSpinLocal (W.chart j) (A.weight j)`
   (`spinLocal_localizedPartition`), where `chartSpinLocal f a = ∫ f·K_a a - ¼∫ f Δ f` is a plain
   chart integral.
2. **Partition independence of `spinLocal`.** The log-determinants do not depend on the
   partition (`AtlasIndependence.spectralInvariants_partition_indep`), and Polyakov expresses
   their variation through `spinLocal`; hence `spinLocal P A W = spinLocal P' A W` for any two
   partitions, either on a spin line with `h⁰ = 0` (`spinLocal_partition_indep_spin`, via
   `spin_polyakov_of_noZeroModes` with the Hodge step discharged) or on a connected scalar atlas
   (`spinLocal_partition_indep_scalar`, via `polyakov_scalar_atlas`). No change of variables
   is needed.

Consequences: `spinLocal_eq_chartIntegral_of_tsupport_subset` (spin, one chart) and its
scalar/two-chart variants. The chart integral depends only on the data on an open set containing
`tsupport f` (`chartSpinLocal_congr`).

## (b) Gates

* `theorem312Compact_of_flatCapDoubleDifference`: under `MatchedMarkedDisks`, h⁰(S) = 0 on all
  four kinds of surfaces (eventually in `n` for the fibres), for **any** choice of cap lengths
  `Lcap n`, the double difference
  `[flatFibre₁ − flatFibre₀] − [cappedBase₁ − cappedBase₀] → 0` implies `Theorem312Compact`.
* `theorem311Compact_of_flatCapDoubleDifference`: the scalar analogue for `Theorem311Compact`
  (structure constants), assuming only that the bases are connected.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.SpinPolyakov

/-! ### Chart integrals -/

/-- The curvature density `K_a · a = -½ Δ_eucl log a` of a chart density `a`. -/
def chartCurvDensity (a : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(chartHeatMetricJetLaplacian (fun w => Real.log (a w)) z) / (2 * a z) * a z

/-- The anomaly integrand of one chart with test weight `g`: `∫ g K_a a − ¼ ∫ g Δ f`. -/
def chartLocalTerm (g f a : ℂ → ℝ) : ℝ :=
  (∫ z : ℂ, (g z : ℂ) * (chartCurvDensity a z : ℂ)).re -
    (∫ z : ℂ, (g z : ℂ) * (chartHeatMetricJetLaplacian f z : ℂ)).re / 4

/-- **The chart form of the Polyakov local term**: `∫ f K_a a dz − ¼ ∫ f Δ_eucl f dz`. -/
def chartSpinLocal (f a : ℂ → ℝ) : ℝ := chartLocalTerm f f a

theorem chartLocalTerm_ite (c : Prop) [Decidable c] (g f a : ℂ → ℝ) :
    chartLocalTerm (fun z => if c then g z else 0) f a = if c then chartLocalTerm g f a else 0 := by
  split_ifs <;> simp [chartLocalTerm]

theorem chartHeatMetricJetLaplacian_congr {f f' : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] f') :
    chartHeatMetricJetLaplacian f z = chartHeatMetricJetLaplacian f' z := by
  unfold chartHeatMetricJetLaplacian
  rw [h.fderiv.fderiv_eq]

/-- **Locality of the chart integral**: it only depends on the density `a` on an open set
containing the support of `f`. -/
theorem chartSpinLocal_congr {f a a' : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : tsupport f ⊆ U) (ha : ∀ z ∈ U, a z = a' z) :
    chartSpinLocal f a = chartSpinLocal f a' := by
  unfold chartSpinLocal chartLocalTerm
  congr 3
  funext z
  by_cases hz : f z = 0
  · simp [hz]
  · have hzU : z ∈ U := hf (subset_tsupport _ hz)
    have hev : (fun w => Real.log (a w)) =ᶠ[𝓝 z] (fun w => Real.log (a' w)) :=
      Filter.eventually_of_mem (hU.mem_nhds hzU) fun w hw => by simp only [ha w hw]
    unfold chartCurvDensity
    rw [chartHeatMetricJetLaplacian_congr hev, ha z hzU]

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- `spinLocal` as a sum of chart terms over the frames of the partition. -/
theorem spinLocal_eq_sum (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (W : ComplexFibreSmoothWeight 𝔛) :
    spinLocal P A W = ∑ k : P.frames, chartLocalTerm
      (fun z => complexFibrePartitionChartWeight 𝔛 P k z * W.chart k.val z) (W.chart k.val)
      (A.weight k.val) := by
  unfold spinLocal complexFibreWeightedCurvatureIntegral
    ComplexFibreSmoothWeight.weightedLaplacianIntegral chartLocalTerm
  rw [Complex.re_sum, Complex.re_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ z, ((W.charts P k z : ℂ) * (complexFibrePartitionComplexWeightTest 𝔛 P k) z) =
      ((complexFibrePartitionChartWeight 𝔛 P k z * W.chart k.val z : ℝ) : ℂ) := by
    intro z
    change (W.chart k.val z : ℂ) * (complexFibrePartitionChartWeight 𝔛 P k z : ℂ) = _
    push_cast; ring
  simp_rw [h1]
  rfl

/-! ### Localized partitions -/

open scoped Classical

/-- The partition weight of a frame index, `0` off the frames. -/
def partitionExt (P : ComplexFibreFiniteFramePartition 𝔛) (k : 𝔛.ι) (p : 𝔐) : ℝ :=
  if h : k ∈ P.frames then P.weight ⟨k, h⟩ p else 0

theorem partitionExt_frameSmooth (P : ComplexFibreFiniteFramePartition 𝔛) (k : 𝔛.ι) :
    ComplexFibreFrameSmoothWeight 𝔛 (partitionExt P k) := by
  intro i
  by_cases h : k ∈ P.frames
  · simpa [partitionExt, h] using P.smooth ⟨k, h⟩ i
  · simpa [partitionExt, h] using (contDiffOn_const (c := (0 : ℝ)))

theorem partitionExt_nonneg (P : ComplexFibreFiniteFramePartition 𝔛) (k : 𝔛.ι) (p : 𝔐) :
    0 ≤ partitionExt P k p := by
  unfold partitionExt
  split_ifs
  · exact P.nonneg _ _
  · exact le_rfl

theorem partitionExt_tsupport (P : ComplexFibreFiniteFramePartition 𝔛) (k : 𝔛.ι) :
    tsupport (partitionExt P k) ⊆ (complexFibreLineFrameChart 𝔛 k).source := by
  by_cases h : k ∈ P.frames
  · have : partitionExt P k = P.weight ⟨k, h⟩ := funext fun p => by simp [partitionExt, h]
    rw [this]
    exact P.support ⟨k, h⟩
  · have : partitionExt P k = 0 := funext fun p => by simp [partitionExt, h]
    rw [this, tsupport_zero]
    exact empty_subset _

theorem partitionExt_sum (P : ComplexFibreFiniteFramePartition 𝔛) {T : Finset 𝔛.ι}
    (hT : P.frames ⊆ T) (p : 𝔐) : ∑ k ∈ T, partitionExt P k p = 1 := by
  rw [← Finset.sum_subset hT (fun k _ hk => by simp [partitionExt, hk]), ← P.sum_one p,
    ← Finset.sum_coe_sort P.frames]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [partitionExt, k.2]

/-- A family of bumps localizing at the chart indices `J`. -/
structure LocalizingFamily (J : Finset 𝔛.ι) (ψ : 𝔛.ι → 𝔐 → ℝ) : Prop where
  smooth : ∀ j ∈ J, ComplexFibreFrameSmoothWeight 𝔛 (ψ j)
  nonneg : ∀ j ∈ J, ∀ p, 0 ≤ ψ j p
  sum_le : ∀ p, ∑ j ∈ J, ψ j p ≤ 1
  support : ∀ j ∈ J, tsupport (ψ j) ⊆ (complexFibreLineFrameChart 𝔛 j).source

/-- The localized weight `[k ∈ J]ψₖ + (1 − ∑ⱼψⱼ)ρₖ`. -/
def localizedWeight (P : ComplexFibreFiniteFramePartition 𝔛) (J : Finset 𝔛.ι)
    (ψ : 𝔛.ι → 𝔐 → ℝ) (k : 𝔛.ι) (p : 𝔐) : ℝ :=
  (if k ∈ J then ψ k p else 0) + (1 - ∑ j ∈ J, ψ j p) * partitionExt P k p

/-- **The localized partition** at `J`. -/
def localizedPartition (P : ComplexFibreFiniteFramePartition 𝔛) (J : Finset 𝔛.ι)
    (ψ : 𝔛.ι → 𝔐 → ℝ) (hψ : LocalizingFamily J ψ) : ComplexFibreFiniteFramePartition 𝔛 where
  frames := J ∪ P.frames
  cover p := by
    obtain ⟨i, hi, hp⟩ := P.cover p
    exact ⟨i, Finset.mem_union_right _ hi, hp⟩
  weight k := localizedWeight P J ψ k.val
  smooth k i := by
    unfold localizedWeight
    refine ContDiffOn.add ?_ (ContDiffOn.mul (contDiffOn_const.sub
      (ContDiffOn.sum fun j hj => hψ.smooth j hj i)) (partitionExt_frameSmooth P k.val i))
    by_cases hk : k.val ∈ J
    · simpa [hk] using hψ.smooth _ hk i
    · simpa [hk] using (contDiffOn_const (c := (0 : ℝ)))
  nonneg k p := by
    unfold localizedWeight
    refine add_nonneg ?_ (mul_nonneg (sub_nonneg.2 (hψ.sum_le p)) (partitionExt_nonneg P _ p))
    split_ifs with hk
    · exact hψ.nonneg _ hk p
    · exact le_rfl
  sum_one p := by
    rw [Finset.sum_coe_sort (J ∪ P.frames) (fun k => localizedWeight P J ψ k p)]
    simp only [localizedWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      partitionExt_sum P Finset.subset_union_right p]
    ring
  support k := by
    refine (tsupport_add_subset _ _).trans (union_subset ?_
      (tsupport_mul_subset_right.trans (partitionExt_tsupport P k.val)))
    by_cases hk : k.val ∈ J
    · simpa [hk] using hψ.support _ hk
    · simp [hk]

variable (P : ComplexFibreFiniteFramePartition 𝔛) (J : Finset 𝔛.ι) (ψ : 𝔛.ι → 𝔐 → ℝ)
  (hψ : LocalizingFamily J ψ) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (W : ComplexFibreSmoothWeight 𝔛)

theorem localizedPartition_mul_chart (hW : ∀ p, W.fn p ≠ 0 → ∑ j ∈ J, ψ j p = 1)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1)
    (k : (localizedPartition P J ψ hψ).frames) (z : ℂ) :
    complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k z * W.chart k.val z =
      if k.val ∈ J then W.chart k.val z else 0 := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 k.val).target
  · rw [complexFibrePartitionChartWeight_apply _ _ _ hz, W.chart_of_mem _ hz]
    set p := (complexFibreLineFrameChart 𝔛 k.val).symm z
    by_cases h0 : W.fn p = 0
    · simp [h0]
    · change localizedWeight P J ψ k.val p * W.fn p = _
      unfold localizedWeight
      rw [hW p h0, sub_self, zero_mul, add_zero]
      split_ifs with hk
      · rw [hWj _ hk p ((complexFibreLineFrameChart 𝔛 k.val).map_target hz) h0, one_mul]
      · rw [zero_mul]
  · have h1 : complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k z = 0 := by
      unfold AtlasPort.complexFibrePartitionChartWeight; exact if_neg hz
    have h2 : W.chart k.val z = 0 := by unfold ComplexFibreSmoothWeight.chart; exact if_neg hz
    simp [h1, h2]

/-- **The local term of a localized partition** is the sum of the chart integrals over `J`. -/
theorem spinLocal_localizedPartition (hW : ∀ p, W.fn p ≠ 0 → ∑ j ∈ J, ψ j p = 1)
    (hWj : ∀ j ∈ J, ∀ p ∈ (complexFibreLineFrameChart 𝔛 j).source, W.fn p ≠ 0 → ψ j p = 1) :
    spinLocal (localizedPartition P J ψ hψ) A W =
      ∑ j ∈ J, chartSpinLocal (W.chart j) (A.weight j) := by
  rw [spinLocal_eq_sum]
  have hk : ∀ k : (localizedPartition P J ψ hψ).frames,
      chartLocalTerm (fun z => complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ)
        k z * W.chart k.val z) (W.chart k.val) (A.weight k.val) =
      if k.val ∈ J then chartSpinLocal (W.chart k.val) (A.weight k.val) else 0 := by
    intro k
    rw [show (fun z => complexFibrePartitionChartWeight 𝔛 (localizedPartition P J ψ hψ) k z *
        W.chart k.val z) = fun z => if k.val ∈ J then W.chart k.val z else 0 from
      funext (localizedPartition_mul_chart P J ψ hψ W hW hWj k), chartLocalTerm_ite]
    rfl
  rw [Finset.sum_congr rfl fun k _ => hk k]
  change ∑ k : ↥(J ∪ P.frames), _ = _
  rw [Finset.sum_coe_sort (J ∪ P.frames)
    (fun k => if k ∈ J then chartSpinLocal (W.chart k) (A.weight k) else 0),
    Finset.sum_ite_mem, Finset.union_inter_cancel_left]

end Generic

/-! ### Partition independence of the local term -/

section Indep

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

open AtlasIndependence in
/-- **`spinLocal` does not depend on the partition** (spin line, h⁰ = 0): both partitions compute
the same log-determinants, and spin Polyakov (Hodge step discharged on spin lines) expresses
their variation as `spinLocal / 24π`. -/
theorem spinLocal_partition_indep_spin (hS : HodgeStar.IsSpinLine 𝔛)
    (P P' : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛) (W : ComplexFibreSmoothWeight 𝔛)
    (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P (W.conformalArea A 1) H₁)) = 0) :
    spinLocal P A W = spinLocal P' A W := by
  have hi := spectralInvariants_partition_indep P P' (A := A) (A' := A) (H := H) (H' := H)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hi₁ := spectralInvariants_partition_indep P P' (A := W.conformalArea A 1)
    (A' := W.conformalArea A 1) (H := H₁) (H' := H₁) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have e := spin_polyakov_of_noZeroModes P A H H₁ W hH hH₁
    (HodgeStar.spinHodgeStep_of_isSpinLine P A hS H W hH) h0 h0₁
  have e' := spin_polyakov_of_noZeroModes P' A H H₁ W hH hH₁
    (HodgeStar.spinHodgeStep_of_isSpinLine P' A hS H W hH) (hi.2.2.2.1 ▸ h0)
    (hi₁.2.2.2.1 ▸ h0₁)
  rw [← hi.2.2.2.2.1, ← hi₁.2.2.2.2.1, e] at e'
  have hπ : (24 * Real.pi) ≠ 0 := by positivity
  field_simp at e'
  exact e'

open AtlasIndependence in
/-- **`spinLocal` does not depend on the partition** (connected scalar atlas, unit metric), via
scalar Polyakov. -/
theorem spinLocal_partition_indep_scalar (hsc : IsScalarAtlas 𝔛) (hconn : ConnectedSpace 𝔐)
    (P P' : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (hH : ∀ i z, H.weight i z = 1)
    (W : ComplexFibreSmoothWeight 𝔛) :
    spinLocal P A W = spinLocal P' A W := by
  have hi := spectralInvariants_partition_indep P P' (A := A) (A' := A) (H := H) (H' := H)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hi₁ := spectralInvariants_partition_indep P P' (A := W.conformalArea A 1)
    (A' := W.conformalArea A 1) (H := H) (H' := H) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have e := polyakov_scalar_atlas hsc P A H hconn hH W
  have e' := polyakov_scalar_atlas hsc P' A H hconn hH W
  have hv : (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re =
      (complexFibrePartitionHeatAreaIntegral 𝔛 P' A).re := hi.2.2.1
  have hv₁ : (complexFibrePartitionHeatAreaIntegral 𝔛 P (W.conformalArea A 1)).re =
      (complexFibrePartitionHeatAreaIntegral 𝔛 P' (W.conformalArea A 1)).re := hi₁.2.2.1
  rw [← hi.1, ← hi₁.1, e, ← hv, ← hv₁] at e'
  have hπ : (12 * Real.pi) ≠ 0 := by positivity
  unfold spinLocal
  have e'' := e'
  field_simp at e''
  linarith

end Indep

/-! ### Locality: one chart and two charts -/

section Locality

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

open scoped Classical

/-- One bump localizing a weight supported in one chart source. -/
theorem exists_localizing_one (W : ComplexFibreSmoothWeight 𝔛) (j : 𝔛.ι)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    ∃ ψ : 𝔛.ι → 𝔐 → ℝ, ∃ _ : LocalizingFamily {j} ψ,
      (∀ p, W.fn p ≠ 0 → ∑ k ∈ ({j} : Finset 𝔛.ι), ψ k p = 1) ∧
      (∀ k ∈ ({j} : Finset 𝔛.ι), ∀ p ∈ (complexFibreLineFrameChart 𝔛 k).source,
        W.fn p ≠ 0 → ψ k p = 1) := by
  obtain ⟨b, hb, hb01, hbs, hb1⟩ := exists_surface_bump 𝔛 j (isClosed_tsupport _) hW
  refine ⟨fun _ => b, ⟨fun k hk => hb, fun k hk p => (hb01 p).1,
    fun p => by simpa using (hb01 p).2, fun k hk => by
      rw [Finset.mem_singleton.mp hk]; exact hbs⟩, fun p hp => ?_, fun k hk p _ hp => ?_⟩
  · simpa using hb1 (subset_tsupport _ hp)
  · exact hb1 (subset_tsupport _ hp)

/-- Two bumps localizing a weight supported in two disjoint chart sources. -/
theorem exists_localizing_two (W : ComplexFibreSmoothWeight 𝔛) {e₁ e₂ : 𝔛.ι} (hne : e₁ ≠ e₂)
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 e₁).source ∪
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    ∃ ψ : 𝔛.ι → 𝔐 → ℝ, ∃ _ : LocalizingFamily {e₁, e₂} ψ,
      (∀ p, W.fn p ≠ 0 → ∑ k ∈ ({e₁, e₂} : Finset 𝔛.ι), ψ k p = 1) ∧
      (∀ k ∈ ({e₁, e₂} : Finset 𝔛.ι), ∀ p ∈ (complexFibreLineFrameChart 𝔛 k).source,
        W.fn p ≠ 0 → ψ k p = 1) := by
  set s₁ := (complexFibreLineFrameChart 𝔛 e₁).source
  set s₂ := (complexFibreLineFrameChart 𝔛 e₂).source
  have hC₁ : tsupport W.fn ∩ s₂ᶜ ⊆ s₁ := fun p hp => by
    rcases hW hp.1 with h | h
    · exact h
    · exact absurd h hp.2
  have hC₂ : tsupport W.fn ∩ s₁ᶜ ⊆ s₂ := fun p hp => by
    rcases hW hp.1 with h | h
    · exact absurd h hp.2
    · exact h
  obtain ⟨b₁, hb₁, hb₁01, hb₁s, hb₁1⟩ := exists_surface_bump 𝔛 e₁
    ((isClosed_tsupport _).inter (complexFibreLineFrameChart 𝔛 e₂).open_source.isClosed_compl) hC₁
  obtain ⟨b₂, hb₂, hb₂01, hb₂s, hb₂1⟩ := exists_surface_bump 𝔛 e₂
    ((isClosed_tsupport _).inter (complexFibreLineFrameChart 𝔛 e₁).open_source.isClosed_compl) hC₂
  have hz₂ : ∀ p ∈ s₁, b₂ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h => hdis.ne_of_mem hp (hb₂s h) rfl
  have hz₁ : ∀ p ∈ s₂, b₁ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h => hdis.ne_of_mem (hb₁s h) hp rfl
  let ψ : 𝔛.ι → 𝔐 → ℝ := fun k => if k = e₁ then b₁ else b₂
  have hψ₁ : ψ e₁ = b₁ := if_pos rfl
  have hψ₂ : ψ e₂ = b₂ := if_neg hne.symm
  have hsum : ∀ p, ∑ k ∈ ({e₁, e₂} : Finset 𝔛.ι), ψ k p = b₁ p + b₂ p := fun p => by
    rw [Finset.sum_pair hne, hψ₁, hψ₂]
  have hone : ∀ p, W.fn p ≠ 0 → (p ∈ s₁ ∧ b₁ p = 1 ∧ b₂ p = 0) ∨ (p ∈ s₂ ∧ b₂ p = 1 ∧ b₁ p = 0) := by
    intro p hp
    have ht := subset_tsupport _ hp
    rcases hW ht with h | h
    · exact Or.inl ⟨h, hb₁1 ⟨ht, fun h' => hdis.ne_of_mem h h' rfl⟩, hz₂ p h⟩
    · exact Or.inr ⟨h, hb₂1 ⟨ht, fun h' => hdis.ne_of_mem h' h rfl⟩, hz₁ p h⟩
  refine ⟨ψ, ⟨fun k hk => ?_, fun k hk p => ?_, fun p => ?_, fun k hk => ?_⟩, fun p hp => ?_,
    fun k hk p hps hp => ?_⟩
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hψ₁]; exact hb₁
    · rw [Finset.mem_singleton.mp hk, hψ₂]; exact hb₂
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hψ₁]; exact (hb₁01 p).1
    · rw [Finset.mem_singleton.mp hk, hψ₂]; exact (hb₂01 p).1
  · rw [hsum]
    by_cases h : b₁ p = 0
    · rw [h, zero_add]; exact (hb₂01 p).2
    · have hp : p ∈ s₁ := hb₁s (subset_tsupport _ h)
      rw [hz₂ p hp, add_zero]; exact (hb₁01 p).2
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hψ₁]; exact hb₁s
    · rw [Finset.mem_singleton.mp hk, hψ₂]; exact hb₂s
  · rw [hsum]
    rcases hone p hp with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2] <;> norm_num
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hψ₁]
      rcases hone p hp with ⟨-, h1, -⟩ | ⟨h, -, -⟩
      · exact h1
      · exact absurd rfl (hdis.ne_of_mem hps h)
    · rw [Finset.mem_singleton.mp hk] at hps ⊢
      rw [hψ₂]
      rcases hone p hp with ⟨h, -, -⟩ | ⟨-, h1, -⟩
      · exact absurd rfl (hdis.ne_of_mem h hps)
      · exact h1

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (W : ComplexFibreSmoothWeight 𝔛)

/-- **Locality of the spin Polyakov local term** (a): on a spin line with h⁰ = 0 at both ends,
the local term of a weight supported in the source of one chart `j` is the chart integral of the
data in that chart. -/
theorem spinLocal_eq_chartIntegral_of_tsupport_subset (hS : HodgeStar.IsSpinLine 𝔛)
    (H H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P (W.conformalArea A 1) H₁)) = 0)
    (j : 𝔛.ι) (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    spinLocal P A W = chartSpinLocal (W.chart j) (A.weight j) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_one W j hW
  rw [spinLocal_partition_indep_spin hS P (localizedPartition P {j} ψ hψ) A H H₁ W hH hH₁ h0 h0₁,
    spinLocal_localizedPartition P {j} ψ hψ A W h1 h2, Finset.sum_singleton]

/-- Two-chart locality (spin line, h⁰ = 0). -/
theorem spinLocal_eq_chartIntegral_two (hS : HodgeStar.IsSpinLine 𝔛)
    (H H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (hH : IsSpinMetric A H) (hH₁ : IsSpinMetric (W.conformalArea A 1) H₁)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P (W.conformalArea A 1) H₁)) = 0)
    {e₁ e₂ : 𝔛.ι} (hne : e₁ ≠ e₂)
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 e₁).source ∪
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    spinLocal P A W = chartSpinLocal (W.chart e₁) (A.weight e₁) +
      chartSpinLocal (W.chart e₂) (A.weight e₂) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_two W hne hdis hW
  rw [spinLocal_partition_indep_spin hS P (localizedPartition P {e₁, e₂} ψ hψ) A H H₁ W hH hH₁
    h0 h0₁, spinLocal_localizedPartition P {e₁, e₂} ψ hψ A W h1 h2, Finset.sum_pair hne]

/-- One-chart locality on a connected scalar atlas (unit metric). -/
theorem spinLocal_eq_chartIntegral_scalar (hsc : IsScalarAtlas 𝔛) (hconn : ConnectedSpace 𝔐)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (hH : ∀ i z, H.weight i z = 1)
    (j : 𝔛.ι) (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    spinLocal P A W = chartSpinLocal (W.chart j) (A.weight j) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_one W j hW
  rw [spinLocal_partition_indep_scalar hsc hconn P (localizedPartition P {j} ψ hψ) A H hH W,
    spinLocal_localizedPartition P {j} ψ hψ A W h1 h2, Finset.sum_singleton]

/-- Two-chart locality on a connected scalar atlas (unit metric). -/
theorem spinLocal_eq_chartIntegral_two_scalar (hsc : IsScalarAtlas 𝔛) (hconn : ConnectedSpace 𝔐)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (hH : ∀ i z, H.weight i z = 1)
    {e₁ e₂ : 𝔛.ι} (hne : e₁ ≠ e₂)
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 e₁).source ∪
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    spinLocal P A W = chartSpinLocal (W.chart e₁) (A.weight e₁) +
      chartSpinLocal (W.chart e₂) (A.weight e₂) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_localizing_two W hne hdis hW
  rw [spinLocal_partition_indep_scalar hsc hconn P (localizedPartition P {e₁, e₂} ψ hψ) A H hH W,
    spinLocal_localizedPartition P {e₁, e₂} ψ hψ A W h1 h2, Finset.sum_pair hne]

end Locality

/-! ### Polyakov in chart form on surfaces -/

section SurfaceChart

open PaperJ ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.SpinGeometry
  ArithCoh.Jorgenson.Degeneration.Conformal

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : FiniteHolAtlas M) (Q : SpinAtlas S) (A : AtlasMetric S.chart)
  (W : ComplexFibreSmoothWeight (surfaceScalarAtlas S))

/-- Spin Polyakov (h⁰ = 0 at both ends, Hodge step discharged) in `log det` form with the
local term still in partition form. -/
theorem surfaceSpinLogDet_conformal
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0) :
    Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W))) -
      Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q A) (spinAnalyticMetric Q A)) =
      spinLocal (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinWeight S Q W) /
        (24 * Real.pi) := by
  have hH₁ : IsSpinMetric ((spinWeight S Q W).conformalArea (spinAnalyticArea Q A) 1)
      (spinAnalyticMetric Q (conformalAtlasMetric S A W)) := by
    rw [← spinAnalyticArea_conformal]; exact isSpinMetric_spinAnalytic S Q _
  have e := spin_polyakov (spinAnalyticPartition Q) (spinAnalyticArea Q A)
    (spinAnalyticMetric Q A) _ (spinWeight S Q W) (isSpinMetric_spinAnalytic S Q A) hH₁
    (surfaceSpinHodgeStep S Q A W)
  have hz := surfaceSpinZeroModeTerm_eq_zero S Q A W h0 h0₁
  unfold surfaceSpinZeroModeTerm at hz
  unfold Lemma62Surface.logDet at e
  rw [spinAnalyticArea_conformal, e]
  linarith

theorem isSpinMetric_conformal_spinAnalytic :
    IsSpinMetric ((spinWeight S Q W).conformalArea (spinAnalyticArea Q A) 1)
      (spinAnalyticMetric Q (conformalAtlasMetric S A W)) := by
  rw [← spinAnalyticArea_conformal]; exact isSpinMetric_spinAnalytic S Q _

/-- **Spin Polyakov in chart form** (one chart): for a weight supported in the source of the
chart `j`, `log det Δ_S(e^Φ A) − log det Δ_S(A) = chartSpinLocal (Φ_j) (A_j) / 24π`. -/
theorem surfaceSpinLogDet_conformal_chart
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0)
    (j : S.ι) (hW : tsupport W.fn ⊆ (S.chart j).source) :
    Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W))) -
      Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q A) (spinAnalyticMetric Q A)) =
      chartSpinLocal (W.chart j) (A.weight j) / (24 * Real.pi) := by
  rw [surfaceSpinLogDet_conformal S Q A W h0 h0₁]
  have h0₁' := h0₁
  rw [spinAnalyticArea_conformal] at h0₁'
  rw [spinLocal_eq_chartIntegral_of_tsupport_subset (spinAnalyticPartition Q)
    (spinAnalyticArea Q A) (spinWeight S Q W) (spinLineAtlas_isSpinLine S Q) _ _
    (isSpinMetric_spinAnalytic S Q A) (isSpinMetric_conformal_spinAnalytic S Q A W) h0 h0₁' j hW]
  rfl

/-- **Spin Polyakov in chart form** (two disjoint charts). -/
theorem surfaceSpinLogDet_conformal_chart_two
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    (h0₁ : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W)))) = 0)
    {e₁ e₂ : S.ι} (hne : e₁ ≠ e₂) (hdis : Disjoint (S.chart e₁).source (S.chart e₂).source)
    (hW : tsupport W.fn ⊆ (S.chart e₁).source ∪ (S.chart e₂).source) :
    Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (conformalAtlasMetric S A W))
        (spinAnalyticMetric Q (conformalAtlasMetric S A W))) -
      Real.log (complexFibreIntegratedZetaDeterminant (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q A) (spinAnalyticMetric Q A)) =
      (chartSpinLocal (W.chart e₁) (A.weight e₁) + chartSpinLocal (W.chart e₂) (A.weight e₂)) /
        (24 * Real.pi) := by
  rw [surfaceSpinLogDet_conformal S Q A W h0 h0₁]
  have h0₁' := h0₁
  rw [spinAnalyticArea_conformal] at h0₁'
  rw [spinLocal_eq_chartIntegral_two (spinAnalyticPartition Q)
    (spinAnalyticArea Q A) (spinWeight S Q W) (spinLineAtlas_isSpinLine S Q) _ _
    (isSpinMetric_spinAnalytic S Q A) (isSpinMetric_conformal_spinAnalytic S Q A W) h0 h0₁' hne
    hdis hW]
  rfl

end SurfaceChart

section ScalarChart

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (hsc : IsScalarAtlas 𝔛) (hconn : ConnectedSpace 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (hH : ∀ i z, H.weight i z = 1)
  (W : ComplexFibreSmoothWeight 𝔛)

include hsc hconn hH in
/-- Scalar Polyakov for the structure constant `c = log det* − log vol`: `Δc = −spinLocal/12π`. -/
theorem structureConst_conformal :
    Lemma62Surface.structureConst 𝔛 P (W.conformalArea A 1) H -
      Lemma62Surface.structureConst 𝔛 P A H = -(spinLocal P A W / (12 * Real.pi)) := by
  have e := polyakov_scalar_atlas hsc P A H hconn hH W
  unfold Lemma62Surface.structureConst Lemma62Surface.logDet Lemma62Surface.vol spinLocal
  have hπ : (12 * Real.pi) ≠ 0 := by positivity
  rw [show ∀ a b c d : ℝ, a - c - (b - d) = (a - b) - (c - d) from fun _ _ _ _ => by ring, e]
  field_simp
  ring

include hsc hconn hH in
/-- **Scalar Polyakov in chart form** (one chart). -/
theorem structureConst_conformal_chart (j : 𝔛.ι)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    Lemma62Surface.structureConst 𝔛 P (W.conformalArea A 1) H -
      Lemma62Surface.structureConst 𝔛 P A H =
      -(chartSpinLocal (W.chart j) (A.weight j) / (12 * Real.pi)) := by
  rw [structureConst_conformal hsc hconn P A H hH W,
    spinLocal_eq_chartIntegral_scalar P A W hsc hconn H hH j hW]

include hsc hconn hH in
/-- **Scalar Polyakov in chart form** (two disjoint charts). -/
theorem structureConst_conformal_chart_two {e₁ e₂ : 𝔛.ι} (hne : e₁ ≠ e₂)
    (hdis : Disjoint (complexFibreLineFrameChart 𝔛 e₁).source
      (complexFibreLineFrameChart 𝔛 e₂).source)
    (hW : tsupport W.fn ⊆ (complexFibreLineFrameChart 𝔛 e₁).source ∪
      (complexFibreLineFrameChart 𝔛 e₂).source) :
    Lemma62Surface.structureConst 𝔛 P (W.conformalArea A 1) H -
      Lemma62Surface.structureConst 𝔛 P A H =
      -((chartSpinLocal (W.chart e₁) (A.weight e₁) + chartSpinLocal (W.chart e₂) (A.weight e₂)) /
        (12 * Real.pi)) := by
  rw [structureConst_conformal hsc hconn P A H hH W,
    spinLocal_eq_chartIntegral_two_scalar P A W hsc hconn H hH hne hdis hW]

end ScalarChart

/-! ### Fibres and bases: Polyakov to the flat neck and to the capped base -/

section Members

open PaperJ ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.SpinGeometry
  ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **Fibre Polyakov to the flat neck** (spin): the change of log det is the neck-chart
integral of the flattening weight against the grafted density. -/
theorem flatFibre_sub_plumbing (h0 : FibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂)
    (h0₁ : FlatFibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂) :
    flatFibreSpinLogDet B τ S hcharts A P e₁ e₂ he₁ he₂ -
        CitedInputs.plumbingSpinLogDet B τ S hcharts A P e₁ e₂ he₁ he₂ =
      chartSpinLocal (fibreFlatChartFn B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
        ((plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight
          (Sum.inr ())) / (24 * Real.pi) := by
  have h := surfaceSpinLogDet_conformal_chart
    (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
    (flatNeckWeight B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
    (@Nat.card_of_isEmpty _ h0) (@Nat.card_of_isEmpty _ h0₁) (Sum.inr ())
    (flatNeckWeight_tsupport_subset B τ S hcharts _ _ A)
  rw [flatNeckWeight_chart] at h
  exact h

/-- **Fibre Polyakov to the flat neck** (scalar structure constant; connected base). -/
theorem flatFibre_sub_plumbing_scalar [ConnectedSpace X]
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    flatFibreStructureConst B τ S hcharts hfirst hsecond A -
        CitedInputs.plumbingStructureConst B τ S hcharts hfirst hsecond A =
      -(chartSpinLocal (fibreFlatChartFn B τ hfirst hsecond A)
        ((finitePlumbingMetric B τ S hcharts hfirst hsecond A).weight (Sum.inr ())) /
          (12 * Real.pi)) := by
  have hsc : IsScalarAtlas (plumbingLineAtlas B τ S hcharts hfirst hsecond A) := by
    unfold plumbingLineAtlas; exact scalarLineAtlas_isScalar _ _ _
  have h := structureConst_conformal_chart hsc (inferInstance : ConnectedSpace (Fiber B τ))
    (plumbingPartition B τ S hcharts hfirst hsecond A) (plumbingArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A) (fun _ _ => rfl)
    (flatNeckWeightScalar B τ S hcharts hfirst hsecond A) (Sum.inr ())
    (flatNeckWeightScalar_tsupport_subset B τ S hcharts hfirst hsecond A)
  rw [flatNeckWeightScalar_chart] at h
  exact h

include he₁ he₂ in
theorem marked_ne : e₁ ≠ e₂ := by
  intro h
  have hd := marked_disjoint B S e₁ e₂ he₁ he₂
  rw [h] at hd
  have h0 : (0 : ℂ) ∈ (S.chart e₂).target :=
    marked_second_disk B S e₂ he₂ (Metric.mem_closedBall_self zero_le_one)
  exact hd.ne_of_mem ((S.chart e₂).map_target h0) ((S.chart e₂).map_target h0) rfl

/-- **Base Polyakov to the capped metric** (spin): the change of log det is the sum of the two
marked-chart integrals. -/
theorem cappedBase_sub_base (L : ℝ) (h0 : CitedInputs.BaseSpinNoHarmonic S hcharts A P)
    (h0₁ : CappedBaseSpinNoHarmonic B S hcharts A e₁ e₂ he₁ he₂ P L) :
    cappedBaseSpinLogDet B S hcharts A e₁ e₂ he₁ he₂ P L -
        CitedInputs.baseSpinLogDet S hcharts A P =
      (chartSpinLocal (capChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) +
        chartSpinLocal (capChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
          (A.weight ⟨S.chart e₂, hcharts e₂⟩)) / (24 * Real.pi) := by
  have h := surfaceSpinLogDet_conformal_chart_two S P (CitedInputs.baseAtlasMetric S hcharts A)
    (cappedBaseWeight B S hcharts A e₁ e₂ he₁ he₂ L) (@Nat.card_of_isEmpty _ h0)
    (@Nat.card_of_isEmpty _ h0₁) (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂) (cappedBaseWeight_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)
  rw [cappedBaseWeight_chart_first, cappedBaseWeight_chart_second] at h
  exact h

/-- **Base Polyakov to the capped metric** (scalar structure constant; connected base). -/
theorem cappedBase_sub_base_scalar [ConnectedSpace X] (L : ℝ) :
    cappedBaseStructureConst B S hcharts A e₁ e₂ he₁ he₂ L -
        CitedInputs.baseStructureConst S hcharts A =
      -((chartSpinLocal (capChartFn (A.weight ⟨S.chart e₁, hcharts e₁⟩) (capRadius L))
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) +
        chartSpinLocal (capChartFn (A.weight ⟨S.chart e₂, hcharts e₂⟩) (capRadius L))
          (A.weight ⟨S.chart e₂, hcharts e₂⟩)) / (12 * Real.pi)) := by
  have hsc : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
    unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _
  have h := structureConst_conformal_chart_two hsc (inferInstance : ConnectedSpace X)
    (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)
    (CitedInputs.baseUnitMetric S hcharts A) (fun _ _ => rfl)
    (cappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L) (marked_ne B S e₁ e₂ he₁ he₂)
    (marked_disjoint B S e₁ e₂ he₁ he₂)
    (cappedBaseWeightScalar_tsupport_subset B S hcharts A e₁ e₂ he₁ he₂ L)
  rw [cappedBaseWeightScalar_chart_first, cappedBaseWeightScalar_chart_second] at h
  exact h

end Members

/-! ### Matched pairs: the local terms cancel -/

section PairLocal

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
  (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
  (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀))) (τ : Parameter)

/-- **The fibre local terms of a matched pair agree** (spin charts). -/
theorem fibreLocal_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀) :
    chartSpinLocal (fibreFlatChartFn B₁ τ hfirst₁ hsecond₁ A₁)
        ((plumbingSpinAtlasMetric B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁).weight (Sum.inr ())) =
      chartSpinLocal (fibreFlatChartFn B₀ τ hfirst₀ hsecond₀ A₀)
        ((plumbingSpinAtlasMetric B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀).weight (Sum.inr ())) := by
  rw [fibreFlatChartFn_eq_of_matched _ _ _ _ _ _ _ _ τ hm]
  exact chartSpinLocal_congr τ.neck.isOpen (flatNeckLogRatio_tsupport_subset_neck τ _ _)
    fun z hz => plumbingSpinAtlasMetric_neck_eq_of_matched _ _ _ _ _ _ _ _ _ _ _ _ τ hm hz

/-- **The fibre local terms of a matched pair agree** (scalar charts). -/
theorem fibreLocal_eq_of_matched_scalar
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀) :
    chartSpinLocal (fibreFlatChartFn B₁ τ hfirst₁ hsecond₁ A₁)
        ((finitePlumbingMetric B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁).weight (Sum.inr ())) =
      chartSpinLocal (fibreFlatChartFn B₀ τ hfirst₀ hsecond₀ A₀)
        ((finitePlumbingMetric B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀).weight (Sum.inr ())) := by
  rw [fibreFlatChartFn_eq_of_matched _ _ _ _ _ _ _ _ τ hm]
  exact chartSpinLocal_congr τ.neck.isOpen (flatNeckLogRatio_tsupport_subset_neck τ _ _)
    fun z hz => finitePlumbingMetric_neck_eq_of_matched _ _ _ _ _ _ _ _ _ _ _ _ τ hm hz

variable (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)

/-- **The base local terms of a matched pair agree**, for every cap radius. -/
theorem baseLocal_eq_of_matched
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀) (δ : ℝ) :
    chartSpinLocal (capChartFn (A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩) δ)
          (A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩) +
        chartSpinLocal (capChartFn (A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩) δ)
          (A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩) =
      chartSpinLocal (capChartFn (A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩) δ)
          (A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩) +
        chartSpinLocal (capChartFn (A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩) δ)
          (A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩) := by
  have h := baseMarked_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
    e₁₀ e₂₀ he₁₀ he₂₀ hm
  have hb₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨S₁.chart e₁₁, hcharts₁ e₁₁⟩ z =
      A₀.weight ⟨S₀.chart e₁₀, hcharts₀ e₁₀⟩ z :=
    fun z hz => h.1 z (Metric.ball_subset_closedBall hz)
  have hb₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, A₁.weight ⟨S₁.chart e₂₁, hcharts₁ e₂₁⟩ z =
      A₀.weight ⟨S₀.chart e₂₀, hcharts₀ e₂₀⟩ z :=
    fun z hz => h.2 z (Metric.ball_subset_closedBall hz)
  rw [capChartFn_congr δ hb₁, capChartFn_congr δ hb₂]
  congr 1
  · exact chartSpinLocal_congr Metric.isOpen_ball
      ((capChartFn_tsupport_subset _ _).trans closedBall_half_subset_ball) hb₁
  · exact chartSpinLocal_congr Metric.isOpen_ball
      ((capChartFn_tsupport_subset _ _).trans closedBall_half_subset_ball) hb₂

end PairLocal

/-! ### The gates -/

section Gates

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.SpinGeometry
  ArithCoh.Jorgenson.Degeneration.Conformal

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

/-- **The C4 gate.** For a matched same-rate pair with h⁰(S) = 0 on the grafted and flat-neck
fibres (eventually), on the bases and on the capped bases, and for any cap lengths `Lcap n`:
if the double difference
`[log det Δ_S(flatFibre₁) − log det Δ_S(flatFibre₀)] − [log det Δ_S(cap₁) − log det Δ_S(cap₀)]`
tends to `0`, then `Theorem312Compact` holds. (The Polyakov steps back to the grafted fibres and
to `(Xᵢ, Aᵢ)` cancel in the pair differences by locality.) -/
theorem theorem312Compact_of_flatCapDoubleDifference
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀)
    (Lcap : ℕ → ℝ)
    (hfib₁ : ∀ᶠ n in atTop,
      FibreSpinNoHarmonic B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ ∧
        FlatFibreSpinNoHarmonic B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hfib₀ : ∀ᶠ n in atTop,
      FibreSpinNoHarmonic B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ ∧
        FlatFibreSpinNoHarmonic B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hcap₁ : ∀ n, CappedBaseSpinNoHarmonic B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n))
    (hcap₀ : ∀ n, CappedBaseSpinNoHarmonic B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
  unfold CitedInputs.Theorem312Compact
  have key : ∀ᶠ n in atTop,
      (flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) +
        (CitedInputs.baseSpinLogDet S₁ hcharts₁ A₁ P₁ - CitedInputs.baseSpinLogDet S₀ hcharts₀ A₀ P₀) =
      CitedInputs.plumbingSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        CitedInputs.plumbingSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ := by
    filter_upwards [hfib₁, hfib₀] with n h₁ h₀
    have f₁ := flatFibre_sub_plumbing B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ h₁.1 h₁.2
    have f₀ := flatFibre_sub_plumbing B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ h₀.1 h₀.2
    have c₁ := cappedBase_sub_base B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) hbase₁ (hcap₁ n)
    have c₀ := cappedBase_sub_base B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n) hbase₀ (hcap₀ n)
    have hf := fibreLocal_eq_of_matched B₁ S₁ hcharts₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁)
      A₁ B₀ S₀ hcharts₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀ (τ n) hm
    have hc := baseLocal_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
      e₁₀ e₂₀ he₁₀ he₂₀ hm (capRadius (Lcap n))
    rw [hf] at f₁
    rw [hc] at c₁
    linarith
  have h := hdd.add_const (CitedInputs.baseSpinLogDet S₁ hcharts₁ A₁ P₁ -
    CitedInputs.baseSpinLogDet S₀ hcharts₀ A₀ P₀)
  rw [zero_add] at h
  exact h.congr' key

/-- **The C3 gate** (scalar analogue). For a matched same-rate pair with connected bases, for
any cap lengths `Lcap n`: if the double difference of structure constants
`[c(flatFibre₁) − c(flatFibre₀)] − [c(cap₁) − c(cap₀)]` tends to `0`, then `Theorem311Compact`
holds. No h⁰ hypothesis is needed (scalar zero modes are the constants). -/
theorem theorem311Compact_of_flatCapDoubleDifference [ConnectedSpace X₁] [ConnectedSpace X₀]
    (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
    (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
    (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀)
    (Lcap : ℕ → ℝ)
    (hdd : Tendsto (fun n =>
      flatFibreStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        flatFibreStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ -
        (cappedBaseStructureConst B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          cappedBaseStructureConst B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem311Compact B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀ hfirst₀
      hsecond₀ A₀ τ := by
  unfold CitedInputs.Theorem311Compact
  have key : ∀ n,
      (flatFibreStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        flatFibreStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ -
        (cappedBaseStructureConst B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          cappedBaseStructureConst B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) +
        (CitedInputs.baseStructureConst S₁ hcharts₁ A₁ - CitedInputs.baseStructureConst S₀ hcharts₀ A₀) =
      CitedInputs.plumbingStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        CitedInputs.plumbingStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ := by
    intro n
    have f₁ := flatFibre_sub_plumbing_scalar B₁ (τ n) S₁ hcharts₁ A₁ hfirst₁ hsecond₁
    have f₀ := flatFibre_sub_plumbing_scalar B₀ (τ n) S₀ hcharts₀ A₀ hfirst₀ hsecond₀
    have c₁ := cappedBase_sub_base_scalar B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n)
    have c₀ := cappedBase_sub_base_scalar B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n)
    have hf := fibreLocal_eq_of_matched_scalar B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀
      hfirst₀ hsecond₀ A₀ (τ n) hm
    have hc := baseLocal_eq_of_matched B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ e₁₁ e₂₁ he₁₁ he₂₁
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
