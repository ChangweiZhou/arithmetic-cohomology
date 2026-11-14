module

public import RequestProject.Jorgenson.JoLu.VolSplitCap
public import RequestProject.Jorgenson.Gluing.ExteriorTransferFamily

/-!
# C2, residual R2: the flat-neck fibre areas split with a common divergent excess

`FibreVolSplit p` (`JoLu/ScalarSplit`) asks for `D n → +∞` with
`vol(flatFibreᵢ(τ n)) = vol(Xᵢ, Aᵢ) + D n` for both members. This file proves it
(`fibreVolSplit`), with no further hypothesis.

**Cross-surface transfer.** The two areas are computed with two matched weight families on the
*scalar* atlases (`baseLineAtlas`, `plumbingLineAtlas`), copied from the spin families of
`Gluing/ExteriorTransferFamily`:

* base `bFam`: `(1 − χ) ψₖ` in the charts of the base partition, `χ₁ = b(z)`, `χ₂ = b(w)` in the two
  marked charts (`b = capBump`, `= 1` on `|u| ≤ ⅝`, `= 0` on `|u| ≥ ⅞`);
* fibre `fFam`: the same `(1 − χ) ψₖ` transported along the exterior inclusion, and
  `χ_N = 1 − Σ` in the neck chart, which reads `neckFn τ z` (`b(z)` / `b(τ/z)` / `1`).

Area does not depend on the weight family (`familyIntegral_eq`). The exterior terms agree
termwise (the flat weight vanishes where `(1 − χ) ψₖ ≠ 0`, `flatW_zero_off_inner`), so

  `vol(flatFibre) = vol(X, A) + fibreExcess`,
  `fibreExcess = ∫ neckFn · flat − ∫ b a₁ − ∫ b a₂`  (`flatFibre_vol_eq`).

`fibreExcess` only reads `τ` and the background on the two marked unit disks, so a matched pair has
the **same** excess (`fibreExcess_congr`). On `4|τ| ≤ |z| ≤ ¼` the neck is the flat cylinder and
`neckFn = 1`, so `fibreExcess ≥ 2π log(1/(16|τ|)) − const → ∞` (`fibreExcess_ge`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.JoLu.VolSplit

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu

/-! ### Area as a family integral -/

section Generic

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

theorem areaDensityLaw (D : ComplexFibreSmoothAreaDensity 𝔛) : DensityLaw 𝔛 D.weight :=
  ⟨fun i => (D.smooth i).continuousOn, fun i j z hz => D.transition i j z hz⟩

theorem vol_eq_ofPartition (P : ComplexFibreFiniteFramePartition 𝔛)
    (D : ComplexFibreSmoothAreaDensity 𝔛) :
    Lemma62Surface.vol 𝔛 P D = (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral D.weight := by
  unfold Lemma62Surface.vol
  rw [SpectralInputs.complexFibrePartitionHeatAreaIntegral_re_eq]
  rfl

/-- **The area is the family integral of the area density, for any weight family.** -/
theorem vol_eq_family (F : ChartWeightFamily 𝔛) (P : ComplexFibreFiniteFramePartition 𝔛)
    (D : ComplexFibreSmoothAreaDensity 𝔛) :
    Lemma62Surface.vol 𝔛 P D = F.familyIntegral D.weight :=
  (vol_eq_ofPartition P D).trans ((ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq F
    (areaDensityLaw D))

theorem family_integrand_integrable (F : ChartWeightFamily 𝔛) {D : 𝔛.ι → ℂ → ℝ}
    (hD : DensityLaw 𝔛 D) (k : F.K) :
    Integrable (fun z => F.chartWeight k z * D (F.chart k) z) :=
  (AtlasPort.chartSupportedRealProduct_continuous (Ω := complexFibreLineFrameTarget 𝔛 (F.chart k))
    (F.chartWeight_continuous k) ((F.chartWeight_tsupport k).trans (F.chartCompact_subset k))
    (hD.continuousOn _)).integrable_of_hasCompactSupport (F.chartWeight_hasCompactSupport k).mul_right

end Generic

theorem capBump_mem (u : ℂ) : 0 ≤ capBump u ∧ capBump u ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - (5 / 8 : ℝ) ^ 2) / ((7 / 8) ^ 2 - (5 / 8) ^ 2))
  have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - (5 / 8 : ℝ) ^ 2) / ((7 / 8) ^ 2 - (5 / 8) ^ 2))
  unfold capBump radialCut
  constructor <;> linarith

/-! ### The base family on the scalar base atlas -/

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

include he₁ in
theorem bBump_sub_first :
    tsupport capBump ⊆
      (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₁).target :=
  capBump_tsupport.trans ((Metric.closedBall_subset_closedBall (show (7/8 : ℝ) ≤ 1 by norm_num)).trans
    (by change _ ⊆ (S.chart e₁).target; rw [he₁]; exact B.first_disk))

include he₂ in
theorem bBump_sub_second :
    tsupport capBump ⊆
      (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₂).target :=
  capBump_tsupport.trans ((Metric.closedBall_subset_closedBall (show (7/8 : ℝ) ≤ 1 by norm_num)).trans
    (by change _ ⊆ (S.chart e₂).target; rw [he₂]; exact B.second_disk))

/-- The bump read in the first marked chart. -/
def bchi₁ : X → ℝ := chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₁ capBump

/-- The bump read in the second marked chart. -/
def bchi₂ : X → ℝ := chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₂ capBump

include he₁ in
theorem bchi₁_continuous : Continuous (bchi₁ S hcharts A e₁) :=
  frameSmooth_continuous _ (chartExtend_frameSmooth _ _ capBump_contDiff capBump_hasCompactSupport
    (bBump_sub_first B S hcharts A e₁ he₁))

include he₂ in
theorem bchi₂_continuous : Continuous (bchi₂ S hcharts A e₂) :=
  frameSmooth_continuous _ (chartExtend_frameSmooth _ _ capBump_contDiff capBump_hasCompactSupport
    (bBump_sub_second B S hcharts A e₂ he₂))

include he₁ in
theorem bchi₁_tsupport : tsupport (bchi₁ S hcharts A e₁) ⊆ (S.chart e₁).source :=
  (chartExtend_tsupport_subset _ _ capBump_hasCompactSupport
    (bBump_sub_first B S hcharts A e₁ he₁)).trans
    (chartExtend_image_subset_source _ _ (bBump_sub_first B S hcharts A e₁ he₁))

include he₂ in
theorem bchi₂_tsupport : tsupport (bchi₂ S hcharts A e₂) ⊆ (S.chart e₂).source :=
  (chartExtend_tsupport_subset _ _ capBump_hasCompactSupport
    (bBump_sub_second B S hcharts A e₂ he₂)).trans
    (chartExtend_image_subset_source _ _ (bBump_sub_second B S hcharts A e₂ he₂))

include he₁ in
theorem bchi₁_apply_first {x : X} (hx : x ∈ B.first.source) :
    bchi₁ S hcharts A e₁ x = capBump (B.first x) := by
  rw [bchi₁, chartExtend_of_mem _ _ (show x ∈ (S.chart e₁).source by rw [he₁]; exact hx)]
  change capBump (S.chart e₁ x) = _
  rw [he₁]

include he₁ in
theorem bchi₁_apply_not {x : X} (hx : x ∉ B.first.source) : bchi₁ S hcharts A e₁ x = 0 :=
  chartExtend_of_not_mem _ _ (show x ∉ (S.chart e₁).source by rw [he₁]; exact hx)

include he₂ in
theorem bchi₂_apply_second {x : X} (hx : x ∈ B.second.source) :
    bchi₂ S hcharts A e₂ x = capBump (B.second x) := by
  rw [bchi₂, chartExtend_of_mem _ _ (show x ∈ (S.chart e₂).source by rw [he₂]; exact hx)]
  change capBump (S.chart e₂ x) = _
  rw [he₂]

include he₂ in
theorem bchi₂_apply_not {x : X} (hx : x ∉ B.second.source) : bchi₂ S hcharts A e₂ x = 0 :=
  chartExtend_of_not_mem _ _ (show x ∉ (S.chart e₂).source by rw [he₂]; exact hx)

/-- `χ = χ₁ + χ₂`. -/
def bchi (x : X) : ℝ := bchi₁ S hcharts A e₁ x + bchi₂ S hcharts A e₂ x

include he₁ he₂ in
theorem bchi_continuous : Continuous (bchi S hcharts A e₁ e₂) :=
  (bchi₁_continuous B S hcharts A e₁ he₁).add (bchi₂_continuous B S hcharts A e₂ he₂)

include he₁ he₂ in
theorem bchi_eq_one_of_inner {x : X} (hx : x ∈ innerSet B) : bchi S hcharts A e₁ e₂ x = 1 := by
  rcases hx with ⟨hs, hn⟩ | ⟨hs, hn⟩
  · have hn2 : x ∉ B.second.source := fun h => Set.disjoint_left.mp B.disjoint hs h
    rw [bchi, bchi₁_apply_first B S hcharts A e₁ he₁ hs, bchi₂_apply_not B S hcharts A e₂ he₂ hn2,
      capBump_one hn.le, add_zero]
  · have hn1 : x ∉ B.first.source := fun h => Set.disjoint_left.mp B.disjoint h hs
    rw [bchi, bchi₁_apply_not B S hcharts A e₁ he₁ hn1, bchi₂_apply_second B S hcharts A e₂ he₂ hs,
      capBump_one hn.le, zero_add]

include he₁ he₂ in
theorem tsupport_one_sub_bchi :
    tsupport (fun x => 1 - bchi S hcharts A e₁ e₂ x) ⊆ (innerSet B)ᶜ := by
  refine closure_minimal (fun x hx => ?_) (innerSet_isOpen B).isClosed_compl
  intro hin
  exact hx (by simp only; rw [bchi_eq_one_of_inner B S hcharts A e₁ e₂ he₁ he₂ hin, sub_self])

variable (Pc : ComplexFibreFiniteFramePartition (CitedInputs.baseLineAtlas S hcharts A))

/-- The exterior weights `(1 − χ) ψₖ`. -/
def bwk (k : Pc.frames) (x : X) : ℝ := (1 - bchi S hcharts A e₁ e₂ x) * Pc.weight k x

include he₁ he₂ in
theorem bwk_continuous (k : Pc.frames) : Continuous (bwk S hcharts A e₁ e₂ Pc k) :=
  (continuous_const.sub (bchi_continuous B S hcharts A e₁ e₂ he₁ he₂)).mul
    (partitionWeight_continuous _ Pc k)

include he₁ he₂ in
theorem tsupport_bwk_inner (k : Pc.frames) :
    tsupport (bwk S hcharts A e₁ e₂ Pc k) ⊆ (innerSet B)ᶜ :=
  (tsupport_mul_subset_left (f := fun x => 1 - bchi S hcharts A e₁ e₂ x)).trans
    (tsupport_one_sub_bchi B S hcharts A e₁ e₂ he₁ he₂)

include he₁ he₂ in
theorem tsupport_bwk_metricExterior (k : Pc.frames) :
    tsupport (bwk S hcharts A e₁ e₂ Pc k) ⊆ (B.metricExterior : Set X) :=
  (tsupport_bwk_inner B S hcharts A e₁ e₂ he₁ he₂ Pc k).trans (innerSet_compl_metricExterior B)

include he₁ he₂ in
theorem tsupport_bwk_exterior (k : Pc.frames) :
    tsupport (bwk S hcharts A e₁ e₂ Pc k) ⊆ (B.exterior : Set X) :=
  (tsupport_bwk_metricExterior B S hcharts A e₁ e₂ he₁ he₂ Pc k).trans (metricExterior_subset B)

theorem tsupport_bwk_source (k : Pc.frames) :
    tsupport (bwk S hcharts A e₁ e₂ Pc k) ⊆ (S.chart k.val).source :=
  (tsupport_mul_subset_right (g := Pc.weight k)).trans (Pc.support k)

theorem sum_bwk (x : X) : ∑ k, bwk S hcharts A e₁ e₂ Pc k x = 1 - bchi S hcharts A e₁ e₂ x := by
  simp only [bwk, ← Finset.mul_sum, Pc.sum_one, mul_one]

/-- **The base weight family** (scalar base atlas). -/
def bFam : ChartWeightFamily (CitedInputs.baseLineAtlas S hcharts A) where
  K := Pc.frames ⊕ Bool
  chart := Sum.elim Subtype.val (fun b => cond b e₂ e₁)
  weight := Sum.elim (bwk S hcharts A e₁ e₂ Pc)
    (fun b => cond b (bchi₂ S hcharts A e₂) (bchi₁ S hcharts A e₁))
  continuous := by
    rintro (k | (_ | _))
    · exact bwk_continuous B S hcharts A e₁ e₂ he₁ he₂ Pc k
    · exact bchi₁_continuous B S hcharts A e₁ he₁
    · exact bchi₂_continuous B S hcharts A e₂ he₂
  sum_one p := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, cond_true, cond_false]
    rw [sum_bwk S hcharts A e₁ e₂ Pc p, bchi]
    ring
  support := by
    rintro (k | (_ | _))
    · exact tsupport_bwk_source S hcharts A e₁ e₂ Pc k
    · exact bchi₁_tsupport B S hcharts A e₁ he₁
    · exact bchi₂_tsupport B S hcharts A e₂ he₂

theorem bFam_chartWeight_first (z : ℂ) :
    (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr false) z = capBump z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₁).target
  · rw [ChartWeightFamily.chartWeight_apply _ hz]
    change chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₁ capBump
      ((complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₁).symm z) = _
    rw [chartExtend_of_mem _ _
        ((complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₁).map_target hz),
      (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₁).right_inv hz]
  · rw [ChartWeightFamily.chartWeight_of_not_mem _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun h =>
      hz (bBump_sub_first B S hcharts A e₁ he₁ h)).symm

theorem bFam_chartWeight_second (z : ℂ) :
    (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr true) z = capBump z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₂).target
  · rw [ChartWeightFamily.chartWeight_apply _ hz]
    change chartExtend (CitedInputs.baseLineAtlas S hcharts A) e₂ capBump
      ((complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₂).symm z) = _
    rw [chartExtend_of_mem _ _
        ((complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₂).map_target hz),
      (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A) e₂).right_inv hz]
  · rw [ChartWeightFamily.chartWeight_of_not_mem _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun h =>
      hz (bBump_sub_second B S hcharts A e₂ he₂ h)).symm

end Base

/-! ### Chart geometry of the scalar plumbing fibre -/

section FibreCharts

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

theorem sInl_target_iff (k : S.ι) (z : ℂ) :
    z ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inl k)).target ↔
      z ∈ (S.chart k).target ∧ (S.chart k).symm z ∈ (B.metricExterior : Set X) := by
  change z ∈ (((S.chart k).subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
    (metricExterior_openEmbedding B τ)).target ↔ _
  rw [OpenPartialHomeomorph.lift_openEmbedding_target, OpenPartialHomeomorph.subtypeRestr_def]
  simp only [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem sInl_symm (k : S.ι) {z : ℂ} (hz : z ∈ (S.chart k).target)
    (hx : (S.chart k).symm z ∈ (B.metricExterior : Set X)) :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inl k)).symm z =
      exteriorInclusion B τ ⟨(S.chart k).symm z, metricExterior_subset B hx⟩ := by
  have ht : z ∈ ((S.chart k).subtypeRestr B.metricExterior_nonempty).target :=
    (sInl_target_iff B τ S hcharts hfirst hsecond A k z).2 ⟨hz, hx⟩
  change metricExteriorInclusion B τ
    (((S.chart k).subtypeRestr B.metricExterior_nonempty).symm z) = _
  have h := (S.chart k).subtypeRestr_symm_apply B.metricExterior_nonempty ht
  simp only [Function.comp_apply] at h
  change exteriorInclusion B τ (metricExteriorToExterior B _) = _
  congr 1
  exact Subtype.ext h

theorem sInl_mem_source (k : S.ι) (x : B.exterior) (hm : (x : X) ∈ (B.metricExterior : Set X))
    (hs : (x : X) ∈ (S.chart k).source) :
    exteriorInclusion B τ x ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inl k)).source := by
  change exteriorInclusion B τ x ∈ (((S.chart k).subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
    (metricExterior_openEmbedding B τ)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨⟨x, hm⟩, ?_, rfl⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact hs

theorem sInr_target :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).target = τ.neck := by
  change ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
    (neck_openEmbedding B τ)).target = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem sInr_symm {z : ℂ} (hz : z ∈ τ.neck) :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).symm z = neckInclusion B τ ⟨z, hz⟩ := by
  change neckInclusion B τ ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm z) = _
  congr 1
  apply Subtype.ext
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv (by simpa using hz)

theorem sInr_apply (z : τ.neck) :
    complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())
      (neckInclusion B τ z) = (z : ℂ) := by
  change (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
    (neck_openEmbedding B τ) (neckInclusion B τ z) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem sInr_source (z : τ.neck) :
    neckInclusion B τ z ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).source := by
  change neckInclusion B τ z ∈ ((τ.neck.openPartialHomeomorphSubtypeCoe
    τ.neck_nonempty).lift_openEmbedding (neck_openEmbedding B τ)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨z, by simp, rfl⟩

theorem sInr_source_iff (p : Fiber B τ) :
    p ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).source ↔ ∃ z, neckInclusion B τ z = p := by
  change p ∈ ((τ.neck.openPartialHomeomorphSubtypeCoe
    τ.neck_nonempty).lift_openEmbedding (neck_openEmbedding B τ)).source ↔ _
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  constructor
  · rintro ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨z, by simp, rfl⟩

/-- **The flat weight vanishes off the `⅝` disks** (in the fibre: away from the flat annulus). -/
theorem flatW_zero_off_inner (x : B.exterior) (hx : (x : X) ∉ innerSet B) :
    (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).fn (exteriorInclusion B τ x) = 0 := by
  change chartExtend (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())
    (fibreFlatChartFn B τ hfirst hsecond A) (exteriorInclusion B τ x) = 0
  by_cases hp : exteriorInclusion B τ x ∈ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).source
  · rw [chartExtend_of_mem _ _ hp]
    obtain ⟨z, hz⟩ := (sInr_source_iff B τ S hcharts hfirst hsecond A _).1 hp
    rw [← hz, sInr_apply]
    apply flatNeckLogRatio_eq_zero_of_not_mem
    intro hann
    have ht := norm_pos_iff.mpr τ.nonzero
    have hzt : (z : ℂ) ∈ B.first.target :=
      B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
    have hw1 := inverse_coordinate_lt_one τ z
    have hwt : τ.value / (z : ℂ) ∈ B.second.target :=
      B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
    rcases (neck_eq_ext_iff B τ z x).1 hz.symm with hb | hb
    · apply hx
      left
      refine ⟨by rw [hb]; exact B.first.map_target hzt, ?_⟩
      rw [hb, B.first.right_inv hzt]
      have := hann.2
      linarith
    · apply hx
      right
      refine ⟨by rw [hb]; exact B.second.map_target hwt, ?_⟩
      rw [hb, B.second.right_inv hwt, norm_div]
      have hz0 : 0 < ‖(z : ℂ)‖ := by linarith [hann.1]
      rw [div_lt_iff₀ hz0]
      linarith [hann.1]
  · exact chartExtend_of_not_mem _ _ hp

end FibreCharts

/-! ### The fibre family on the scalar plumbing atlas -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (CitedInputs.baseLineAtlas S hcharts A))

/-- The neck weight `χ_N = 1 − Σₖ extZ ((1 − χ) ψₖ)`. -/
def fchiN (p : Fiber B τ) : ℝ := 1 - ∑ k, extZ B τ (bwk S hcharts A e₁ e₂ Pc k) p

theorem fchiN_ext (x : B.exterior) :
    fchiN B τ S hcharts A e₁ e₂ Pc (exteriorInclusion B τ x) = bchi S hcharts A e₁ e₂ x := by
  rw [fchiN]
  simp only [extZ_apply]
  rw [sum_bwk]; ring

theorem fchiN_off {p : Fiber B τ} (hp : ¬ ∃ x : B.exterior, exteriorInclusion B τ x = p) :
    fchiN B τ S hcharts A e₁ e₂ Pc p = 1 := by
  rw [fchiN]
  simp only [extZ_off B τ _ hp, Finset.sum_const_zero, sub_zero]

include he₁ he₂ in
theorem bchi_zero_of_outer {x : X} (hx : x ∈ outerSet B) : bchi S hcharts A e₁ e₂ x = 0 := by
  have h1 : bchi₁ S hcharts A e₁ x = 0 := by
    by_cases hs : x ∈ B.first.source
    · rw [bchi₁_apply_first B S hcharts A e₁ he₁ hs]
      apply capBump_zero
      by_contra hlt
      apply hx
      left
      exact ⟨B.first x, by simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hlt).le,
        B.first.left_inv hs⟩
    · exact bchi₁_apply_not B S hcharts A e₁ he₁ hs
  have h2 : bchi₂ S hcharts A e₂ x = 0 := by
    by_cases hs : x ∈ B.second.source
    · rw [bchi₂_apply_second B S hcharts A e₂ he₂ hs]
      apply capBump_zero
      by_contra hlt
      apply hx
      right
      exact ⟨B.second x, by simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hlt).le,
        B.second.left_inv hs⟩
    · exact bchi₂_apply_not B S hcharts A e₂ he₂ hs
  rw [bchi, h1, h2, add_zero]

include he₁ he₂ in
theorem fchiN_tsupport :
    tsupport (fchiN B τ S hcharts A e₁ e₂ Pc) ⊆ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).source := by
  set O : Set (Fiber B τ) := exteriorInclusion B τ '' (Subtype.val ⁻¹' outerSet B)
  have hO : IsOpen O := (exterior_openEmbedding B τ).isOpenMap _
    ((outerSet_isOpen B).preimage continuous_subtype_val)
  have h0 : tsupport (fchiN B τ S hcharts A e₁ e₂ Pc) ⊆ Oᶜ := by
    refine closure_minimal (fun p hp hpO => ?_) hO.isClosed_compl
    obtain ⟨x, hx, rfl⟩ := hpO
    exact hp (by rw [fchiN_ext, bchi_zero_of_outer B S hcharts A e₁ e₂ he₁ he₂ hx])
  refine h0.trans fun p hp => ?_
  rcases fiber_cover B τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · have hx : (x : X) ∉ outerSet B := fun h => hp ⟨x, h, rfl⟩
    simp only [outerSet, mem_compl_iff, not_not] at hx
    rcases hx with ⟨u, hu, hxu⟩ | ⟨u, hu, hxu⟩
    · have hut : u ∈ B.first.target :=
        B.first_disk ((Metric.closedBall_subset_closedBall (by norm_num)) hu)
      have hs : (x : X) ∈ B.first.source := by rw [← hxu]; exact B.first.map_target hut
      have h1 : ‖B.first x‖ < 1 := by
        rw [← hxu, B.first.right_inv hut]
        have : ‖u‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        linarith
      rw [ext_eq_neck_first B τ x hs h1]; exact sInr_source B τ S hcharts hfirst hsecond A _
    · have hut : u ∈ B.second.target :=
        B.second_disk ((Metric.closedBall_subset_closedBall (by norm_num)) hu)
      have hs : (x : X) ∈ B.second.source := by rw [← hxu]; exact B.second.map_target hut
      have h1 : ‖B.second x‖ < 1 := by
        rw [← hxu, B.second.right_inv hut]
        have : ‖u‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        linarith
      rw [ext_eq_neck_second B τ x hs h1]; exact sInr_source B τ S hcharts hfirst hsecond A _
  · exact sInr_source B τ S hcharts hfirst hsecond A z

include he₁ he₂ in
theorem fextZ_bwk_tsupport (k : Pc.frames) :
    tsupport (extZ B τ (bwk S hcharts A e₁ e₂ Pc k)) ⊆ (complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inl k.val)).source := by
  refine (extZ_tsupport B τ (tsupport_bwk_exterior B S hcharts A e₁ e₂ he₁ he₂ Pc k)).trans ?_
  rintro _ ⟨x, hx, rfl⟩
  exact sInl_mem_source B τ S hcharts hfirst hsecond A k.val x
    (tsupport_bwk_metricExterior B S hcharts A e₁ e₂ he₁ he₂ Pc k hx)
    (tsupport_bwk_source S hcharts A e₁ e₂ Pc k hx)

/-- **The fibre weight family** (scalar plumbing atlas). -/
def fFam : ChartWeightFamily (plumbingLineAtlas B τ S hcharts hfirst hsecond A) where
  K := Pc.frames ⊕ Unit
  chart := Sum.elim (fun k => Sum.inl k.val) (fun _ => Sum.inr ())
  weight := Sum.elim (fun k => extZ B τ (bwk S hcharts A e₁ e₂ Pc k))
    (fun _ => fchiN B τ S hcharts A e₁ e₂ Pc)
  continuous := by
    rintro (k | _)
    · exact extZ_continuous B τ (bwk_continuous B S hcharts A e₁ e₂ he₁ he₂ Pc k)
        (tsupport_bwk_exterior B S hcharts A e₁ e₂ he₁ he₂ Pc k)
    · exact continuous_const.sub (continuous_finset_sum _ fun k _ =>
        extZ_continuous B τ (bwk_continuous B S hcharts A e₁ e₂ he₁ he₂ Pc k)
          (tsupport_bwk_exterior B S hcharts A e₁ e₂ he₁ he₂ Pc k))
  sum_one p := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, fchiN]
    ring
  support := by
    rintro (k | _)
    · exact fextZ_bwk_tsupport B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc k
    · exact fchiN_tsupport B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc

include he₁ he₂ in
theorem fchiN_neck (z : τ.neck) :
    fchiN B τ S hcharts A e₁ e₂ Pc (neckInclusion B τ z) =
      if 1 / 4 < ‖(z : ℂ)‖ then capBump z
      else if 1 / 4 < ‖τ.value / (z : ℂ)‖ then capBump (τ.value / z) else 1 := by
  have hzt : (z : ℂ) ∈ B.first.target :=
    B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
  have hw1 := inverse_coordinate_lt_one τ z
  have hwt : τ.value / (z : ℂ) ∈ B.second.target :=
    B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
  by_cases h1 : 1 / 4 < ‖(z : ℂ)‖
  · rw [if_pos h1]
    have hs := B.first.map_target hzt
    have hext : B.first.symm z ∈ (B.exterior : Set X) := B.first_outer_mem_exterior hs
      (by rw [B.first.right_inv hzt]; exact h1)
    have he : exteriorInclusion B τ ⟨_, hext⟩ = neckInclusion B τ z :=
      (neck_eq_ext_iff B τ z ⟨_, hext⟩).2 (Or.inl rfl)
    rw [← he, fchiN_ext, bchi, bchi₁_apply_first B S hcharts A e₁ he₁ hs,
      bchi₂_apply_not B S hcharts A e₂ he₂ (fun h => Set.disjoint_left.mp B.disjoint hs h),
      B.first.right_inv hzt, add_zero]
  · rw [if_neg h1]
    by_cases h2 : 1 / 4 < ‖τ.value / (z : ℂ)‖
    · rw [if_pos h2]
      have hs := B.second.map_target hwt
      have hext : B.second.symm (τ.value / z) ∈ (B.exterior : Set X) := by
        intro hdel
        rcases hdel with hd | hd
        · exact Set.disjoint_left.mp B.disjoint
            (deletedDisk_subset_source B.first B.first_disk hd) hs
        · obtain ⟨u, hu, hxu⟩ := hd
          have hut := quarter_disk_subset B.second_disk hu
          have : u = τ.value / z := by
            have := congrArg B.second hxu
            rwa [B.second.right_inv hut, B.second.right_inv hwt] at this
          subst this
          have : ‖τ.value / (z : ℂ)‖ ≤ 1 / 4 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hu
          linarith
      have he : exteriorInclusion B τ ⟨_, hext⟩ = neckInclusion B τ z :=
        (neck_eq_ext_iff B τ z ⟨_, hext⟩).2 (Or.inr rfl)
      rw [← he, fchiN_ext, bchi, bchi₂_apply_second B S hcharts A e₂ he₂ hs,
        bchi₁_apply_not B S hcharts A e₁ he₁ (fun h => Set.disjoint_left.mp B.disjoint h hs),
        B.second.right_inv hwt, zero_add]
    · rw [if_neg h2]
      apply fchiN_off
      rintro ⟨x, hx⟩
      rcases (neck_eq_ext_iff B τ z x).1 hx with hb | hb
      · have hs : (x : X) ∈ B.first.source := by rw [hb]; exact B.first.map_target hzt
        have := B.exterior_norm_first x hs
        rw [hb, B.first.right_inv hzt] at this
        exact h1 this
      · have hs : (x : X) ∈ B.second.source := by rw [hb]; exact B.second.map_target hwt
        have := B.exterior_norm_second x hs
        rw [hb, B.second.right_inv hwt] at this
        exact h2 this

end Fibre

/-! ### The neck weight and the excess -/

/-- The neck weight read in the neck chart: `b(z)` on the first end, `b(τ/z)` on the second end,
`1` in the middle, `0` off the neck. -/
def neckFn (τ : Parameter) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ τ.neck then
    (if 1 / 4 < ‖z‖ then capBump z else if 1 / 4 < ‖τ.value / z‖ then capBump (τ.value / z) else 1)
    else 0

theorem neckFn_mem (τ : Parameter) (z : ℂ) : 0 ≤ neckFn τ z ∧ neckFn τ z ≤ 1 := by
  unfold neckFn
  split_ifs
  · exact capBump_mem _
  · exact capBump_mem _
  · norm_num
  · norm_num

/-- The neck area integral `∫ neckFn · e^{Φ} · grafted = ∫ neckFn · flat`. -/
def neckInt (τ : Parameter) (a₁ a₂ : ℂ → ℝ) : ℝ :=
  ∫ z, neckFn τ z * (Real.exp (flatNeckLogRatio τ a₁ a₂ z) * neckDensity τ a₁ a₂ z)

/-- `∫ b a` over a marked disk. -/
def bumpInt (a : ℂ → ℝ) : ℝ := ∫ z, capBump z * a z

/-- **The fibre area excess.** -/
def fibreExcess (τ : Parameter) (a₁ a₂ b₁ b₂ : ℂ → ℝ) : ℝ :=
  neckInt τ a₁ a₂ - (bumpInt b₂ + bumpInt b₁)

theorem neckInt_congr (τ : Parameter) {a₁ a₂ a₁' a₂' : ℂ → ℝ}
    (h₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, a₁ z = a₁' z)
    (h₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, a₂ z = a₂' z) :
    neckInt τ a₁ a₂ = neckInt τ a₁' a₂' := by
  unfold neckInt
  rw [flatNeckLogRatio_congr τ a₁ a₂ h₁ h₂]
  congr 1
  funext z
  classical
  by_cases hz : z ∈ τ.neck
  · rw [neckDensity_congr τ a₁ a₂ h₁ h₂ hz]
  · simp [neckFn, hz]

theorem bumpInt_congr {a a' : ℂ → ℝ} (h : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, a z = a' z) :
    bumpInt a = bumpInt a' := by
  unfold bumpInt
  congr 1
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · rw [h z hz]
  · have : capBump z = 0 := capBump_zero (by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz; linarith)
    simp [this]

/-! ### The area identity on one surface -/

section Area

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (CitedInputs.baseLineAtlas S hcharts A))

/-- The flat-neck fibre area density. -/
abbrev flatArea : ComplexFibreSmoothAreaDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).conformalArea
    (plumbingArea B τ S hcharts hfirst hsecond A) 1

theorem neckChartWeight_eq (z : ℂ) :
    (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr ()) z =
      neckFn τ z := by
  classical
  by_cases hz : z ∈ τ.neck
  · have ht : z ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inr ())).target := by
      rw [sInr_target]; exact hz
    rw [ChartWeightFamily.chartWeight_apply _ ht]
    change fchiN B τ S hcharts A e₁ e₂ Pc ((complexFibreLineFrameChart
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inr ())).symm z) = _
    rw [sInr_symm B τ S hcharts hfirst hsecond A hz,
      fchiN_neck B τ S hcharts A e₁ e₂ he₁ he₂ Pc ⟨z, hz⟩]
    simp [neckFn, hz]
  · have ht : z ∉ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inr ())).target := by
      rw [sInr_target]; exact hz
    rw [ChartWeightFamily.chartWeight_of_not_mem _ ht]
    simp [neckFn, hz]

theorem neck_term (z : ℂ) :
    (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr ()) z *
        (flatArea B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) z =
      neckFn τ z * (Real.exp (flatNeckLogRatio τ (A.weight ⟨B.first, hfirst⟩)
        (A.weight ⟨B.second, hsecond⟩) z) *
          neckDensity τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) z) := by
  rw [neckChartWeight_eq]
  change neckFn τ z * (Real.exp (1 * (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart
    (Sum.inr ()) z) * neckDensity τ _ _ z) = _
  rw [flatNeckWeightScalar_chart, one_mul]

theorem exterior_term (k : Pc.frames) (z : ℂ) :
    (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
        (flatArea B τ S hcharts hfirst hsecond A).weight (Sum.inl k.val) z =
      (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
        (CitedInputs.baseArea S hcharts A).weight k.val z := by
  by_cases hz : z ∈ (S.chart k.val).target ∧
      (S.chart k.val).symm z ∈ (B.metricExterior : Set X)
  · have htF : z ∈ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inl k.val)).target := (sInl_target_iff B τ S hcharts hfirst hsecond A k.val z).2 hz
    have htX : z ∈ (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A)
        k.val).target := hz.1
    rw [ChartWeightFamily.chartWeight_apply _ htF, ChartWeightFamily.chartWeight_apply _ htX]
    change extZ B τ (bwk S hcharts A e₁ e₂ Pc k) ((complexFibreLineFrameChart
        (plumbingLineAtlas B τ S hcharts hfirst hsecond A) (Sum.inl k.val)).symm z) *
        (Real.exp (1 * (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).chart
          (Sum.inl k.val) z) * A.weight ⟨S.chart k.val, hcharts k.val⟩ z) =
      bwk S hcharts A e₁ e₂ Pc k ((S.chart k.val).symm z) *
        A.weight ⟨S.chart k.val, hcharts k.val⟩ z
    rw [sInl_symm B τ S hcharts hfirst hsecond A k.val hz.1 hz.2, extZ_apply]
    by_cases h0 : bwk S hcharts A e₁ e₂ Pc k ((S.chart k.val).symm z) = 0
    · simp only [h0, zero_mul]
    · have hin : (S.chart k.val).symm z ∉ innerSet B := fun h =>
        tsupport_bwk_inner B S hcharts A e₁ e₂ he₁ he₂ Pc k (subset_tsupport _ h0) h
      rw [ComplexFibreSmoothWeight.chart_of_mem _ _ htF,
        sInl_symm B τ S hcharts hfirst hsecond A k.val hz.1 hz.2,
        flatW_zero_off_inner B τ S hcharts hfirst hsecond A _ hin]
      simp
  · have hnF : z ∉ (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (Sum.inl k.val)).target := fun h =>
      hz ((sInl_target_iff B τ S hcharts hfirst hsecond A k.val z).1 h)
    rw [ChartWeightFamily.chartWeight_of_not_mem _ hnF, zero_mul]
    by_cases htX : z ∈ (complexFibreLineFrameChart (CitedInputs.baseLineAtlas S hcharts A)
        k.val).target
    · rw [ChartWeightFamily.chartWeight_apply _ htX]
      have hm : (S.chart k.val).symm z ∉ (B.metricExterior : Set X) := fun h => hz ⟨htX, h⟩
      change 0 = bwk S hcharts A e₁ e₂ Pc k ((S.chart k.val).symm z) * _
      rw [image_eq_zero_of_notMem_tsupport fun h =>
        hm (tsupport_bwk_metricExterior B S hcharts A e₁ e₂ he₁ he₂ Pc k h), zero_mul]
    · rw [ChartWeightFamily.chartWeight_of_not_mem _ htX, zero_mul]

include he₁ he₂ in
/-- **Area of the flat-neck fibre** = base area + the fibre excess. -/
theorem flatFibre_vol_eq :
    Lemma62Surface.vol (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (flatArea B τ S hcharts hfirst hsecond A) =
      Lemma62Surface.vol (CitedInputs.baseLineAtlas S hcharts A)
          (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A) +
        fibreExcess τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩)
          (A.weight ⟨S.chart e₁, hcharts e₁⟩) (A.weight ⟨S.chart e₂, hcharts e₂⟩) := by
  set Pc := CitedInputs.basePartition S hcharts A
  rw [vol_eq_family (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc),
    vol_eq_family (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc)]
  unfold ChartWeightFamily.familyIntegral
  change (∑ k : Pc.frames ⊕ Unit, ∫ z,
        (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight k z *
          (flatArea B τ S hcharts hfirst hsecond A).weight
            ((fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chart k) z) =
    (∑ k : Pc.frames ⊕ Bool, ∫ z, (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight k z *
        (CitedInputs.baseArea S hcharts A).weight
          ((bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chart k) z) + _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  change (∑ k : Pc.frames, ∫ z,
        (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
          (flatArea B τ S hcharts hfirst hsecond A).weight (Sum.inl k.val) z) +
      (∑ u : Unit, ∫ z,
        (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr u) z *
          (flatArea B τ S hcharts hfirst hsecond A).weight (Sum.inr ()) z) =
    ((∑ k : Pc.frames, ∫ z, (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
        (CitedInputs.baseArea S hcharts A).weight k.val z) +
      ((∫ z, (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr true) z *
          (CitedInputs.baseArea S hcharts A).weight e₂ z) +
        ∫ z, (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inr false) z *
          (CitedInputs.baseArea S hcharts A).weight e₁ z)) + _
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  have hext : ∀ k : Pc.frames, (∫ z,
      (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
        (flatArea B τ S hcharts hfirst hsecond A).weight (Sum.inl k.val) z) =
      ∫ z, (bFam B S hcharts A e₁ e₂ he₁ he₂ Pc).chartWeight (Sum.inl k) z *
        (CitedInputs.baseArea S hcharts A).weight k.val z := fun k =>
    integral_congr_ae (Eventually.of_forall
      (exterior_term B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc k))
  rw [Finset.sum_congr rfl fun k _ => hext k]
  simp only [neck_term, bFam_chartWeight_first, bFam_chartWeight_second]
  unfold fibreExcess neckInt bumpInt
  change _ = _ + ((∫ z, capBump z * A.weight ⟨S.chart e₂, hcharts e₂⟩ z) +
    ∫ z, capBump z * A.weight ⟨S.chart e₁, hcharts e₁⟩ z) + _
  ring

include he₁ he₂ Pc in
/-- The neck integrand is integrable (it is a family integrand). -/
theorem neckInt_integrable :
    Integrable (fun z => neckFn τ z * (Real.exp (flatNeckLogRatio τ (A.weight ⟨B.first, hfirst⟩)
        (A.weight ⟨B.second, hsecond⟩) z) *
          neckDensity τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) z)) := by
  have h := family_integrand_integrable (fFam B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc)
    (areaDensityLaw (flatArea B τ S hcharts hfirst hsecond A)) (Sum.inr ())
  refine h.congr (Eventually.of_forall fun z => ?_)
  exact neck_term B τ S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ Pc z

end Area

/-! ### Divergence of the fibre excess -/

section Divergence

theorem neckFn_central (τ : Parameter) {z : ℂ} (hz : z ∈ annulus (4 * ‖τ.value‖) (1 / 4)) :
    z ∈ τ.neck ∧ neckFn τ z = 1 ∧ ‖neckSwap τ z‖ ≤ 1 / 4 := by
  classical
  have ht := norm_pos_iff.mpr τ.nonzero
  have hz0 : 0 < ‖z‖ := by linarith [hz.1]
  have hn : z ∈ τ.neck := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsw : ‖τ.value / z‖ ≤ 1 / 4 := by
    rw [norm_div, div_le_iff₀ hz0]; linarith [hz.1]
  refine ⟨hn, ?_, hsw⟩
  have h1 : ¬ (1 / 4 < ‖z‖) := not_lt.2 hz.2
  have h2 : ¬ (1 / 4 < ‖τ.value / z‖) := not_lt.2 hsw
  unfold neckFn
  rw [if_pos hn, if_neg h1, if_neg h2]

/-- Pointwise: the neck integrand dominates the flat cylinder on `4|τ| ≤ |z| ≤ ¼`. -/
theorem neck_integrand_ge (τ : Parameter) {a₁ a₂ : ℂ → ℝ}
    (hp₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₁ z) (hp₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₂ z)
    (z : ℂ) :
    annulusDensity (4 * ‖τ.value‖) (1 / 4) z ≤
      neckFn τ z * (Real.exp (flatNeckLogRatio τ a₁ a₂ z) * neckDensity τ a₁ a₂ z) := by
  classical
  by_cases hn : z ∈ τ.neck
  · have hA₁ : 0 < a₁ z := hp₁ z (neck_mem_ball hn)
    have hA₂ : 0 < a₂ (neckSwap τ z) := hp₂ _ (neck_mem_ball (neckSwap_mem τ hn))
    have hN := neckDensity_pos τ a₁ a₂ hn hA₁ hA₂
    have hF := flatNeckDensity_pos τ a₁ a₂ hn hA₁ hA₂
    have he : Real.exp (flatNeckLogRatio τ a₁ a₂ z) * neckDensity τ a₁ a₂ z =
        flatNeckDensity τ a₁ a₂ z := by
      have : flatNeckLogRatio τ a₁ a₂ z =
          Real.log (flatNeckDensity τ a₁ a₂ z / neckDensity τ a₁ a₂ z) := by
        simp [flatNeckLogRatio, hn]
      rw [this, Real.exp_log (div_pos hF hN)]
      field_simp
    rw [he]
    by_cases ha : z ∈ annulus (4 * ‖τ.value‖) (1 / 4)
    · obtain ⟨-, h1, hsw⟩ := neckFn_central τ ha
      rw [h1, one_mul, flatNeckDensity_central τ a₁ a₂ hn ha.2 hsw]
      rw [annulusDensity, indicator_of_mem ha]
    · rw [annulusDensity, indicator_of_notMem ha]
      exact mul_nonneg (neckFn_mem τ z).1 hF.le
  · have ha : z ∉ annulus (4 * ‖τ.value‖) (1 / 4) := fun h => hn (neckFn_central τ h).1
    rw [annulusDensity, indicator_of_notMem ha]
    simp [neckFn, hn]

/-- **Lower bound for the neck area**: `neckInt ≥ 2π log(1/(16|τ|))`. -/
theorem neckInt_ge (τ : Parameter) {a₁ a₂ : ℂ → ℝ}
    (hp₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₁ z) (hp₂ : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < a₂ z)
    (hint : Integrable (fun z => neckFn τ z *
      (Real.exp (flatNeckLogRatio τ a₁ a₂ z) * neckDensity τ a₁ a₂ z))) :
    2 * Real.pi * Real.log ((1 / 4) / (4 * ‖τ.value‖)) ≤ neckInt τ a₁ a₂ := by
  have ht := norm_pos_iff.mpr τ.nonzero
  have hr : 0 < 4 * ‖τ.value‖ := by linarith
  have hrR : 4 * ‖τ.value‖ ≤ 1 / 4 := by linarith [τ.small]
  rw [← annulus_integral hr hrR]
  exact integral_mono (annulusDensity_integrable hr) hint (neck_integrand_ge τ hp₁ hp₂)

end Divergence

/-! ### R2 on a geometric pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- The common fibre excess of the pair at `τ n` (read on member 1). -/
def pairFibreExcess (n : ℕ) : ℝ :=
  fibreExcess (p.τ n) (p.A₁.weight ⟨p.B₁.first, p.hfirst₁⟩) (p.A₁.weight ⟨p.B₁.second, p.hsecond₁⟩)
    (p.A₁.weight ⟨p.S₁.chart p.e₁₁, p.hcharts₁ p.e₁₁⟩)
    (p.A₁.weight ⟨p.S₁.chart p.e₂₁, p.hcharts₁ p.e₂₁⟩)

theorem flatVol₁_eq (n : ℕ) : flatVol₁ p n = baseVol₁ p + pairFibreExcess p n :=
  flatFibre_vol_eq p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁

/-- Member 0 has the same excess: its marked disks carry the same background, and the neck
depends only on `τ` and those disks. -/
theorem flatVol₀_eq (n : ℕ) : flatVol₀ p n = baseVol₀ p + pairFibreExcess p n := by
  have hS := baseMarked_eq_of_matched p.B₁ p.S₁ p.hcharts₁ p.A₁ p.B₀ p.S₀ p.hcharts₀ p.A₀
    p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.matched
  have hB := p.matched
  rw [flatVol₀, flatFibre_vol_eq p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀
    p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀, pairFibreExcess, fibreExcess, fibreExcess,
    neckInt_congr (p.τ n) (fun z hz => ((hB z (Metric.ball_subset_closedBall hz)).1).symm)
      (fun z hz => ((hB z (Metric.ball_subset_closedBall hz)).2).symm),
    bumpInt_congr fun z hz => (hS.1 z hz).symm, bumpInt_congr fun z hz => (hS.2 z hz).symm]
  rfl

theorem pairFibreExcess_ge (n : ℕ) :
    2 * Real.pi * Real.log ((1 / 4) / (4 * ‖(p.τ n).value‖)) -
        (bumpInt (p.A₁.weight ⟨p.S₁.chart p.e₂₁, p.hcharts₁ p.e₂₁⟩) +
          bumpInt (p.A₁.weight ⟨p.S₁.chart p.e₁₁, p.hcharts₁ p.e₁₁⟩)) ≤ pairFibreExcess p n := by
  unfold pairFibreExcess fibreExcess
  have h := neckInt_ge (p.τ n) (baseMetric_marked_pos p.A₁ p.hfirst₁ p.B₁.first_disk)
    (baseMetric_marked_pos p.A₁ p.hsecond₁ p.B₁.second_disk)
    (neckInt_integrable p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁
      p.he₁₁ p.he₂₁ (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁))
  linarith

/-- **The fibre excess diverges** (`τ n → 0`). -/
theorem pairFibreExcess_tendsto : Tendsto (pairFibreExcess p) atTop atTop := by
  set C := bumpInt (p.A₁.weight ⟨p.S₁.chart p.e₂₁, p.hcharts₁ p.e₂₁⟩) +
    bumpInt (p.A₁.weight ⟨p.S₁.chart p.e₁₁, p.hcharts₁ p.e₁₁⟩)
  have hpos : ∀ n, 0 < ‖(p.τ n).value‖ := fun n => norm_pos_iff.mpr (p.τ n).nonzero
  have hnorm : Tendsto (fun n => ‖(p.τ n).value‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using p.τ_tendsto.norm) (Eventually.of_forall hpos)
  have hlog : Tendsto (fun n => -Real.log ‖(p.τ n).value‖) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnorm)
  have hlin : Tendsto (fun n => 2 * Real.pi * (Real.log (1 / 16) + -Real.log ‖(p.τ n).value‖) - C)
      atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_left _ _ hlog).const_mul_atTop
      (by positivity))
  refine tendsto_atTop_mono (fun n => ?_) hlin
  have h := pairFibreExcess_ge p n
  have he : Real.log ((1 / 4) / (4 * ‖(p.τ n).value‖)) =
      Real.log (1 / 16) + -Real.log ‖(p.τ n).value‖ := by
    rw [show (1 / 4 : ℝ) / (4 * ‖(p.τ n).value‖) = (1 / 16) * ‖(p.τ n).value‖⁻¹ by
      field_simp; ring, Real.log_mul (by norm_num) (inv_ne_zero (hpos n).ne'), Real.log_inv]
  rw [he] at h
  exact h

/-- **R2: `FibreVolSplit p`** (no hypothesis). -/
theorem fibreVolSplit : FibreVolSplit p :=
  ⟨pairFibreExcess p, pairFibreExcess_tendsto p, fun n => ⟨flatVol₁_eq p n, flatVol₀_eq p n⟩⟩

end Pair

end ArithCoh.Jorgenson.JoLu.VolSplit
