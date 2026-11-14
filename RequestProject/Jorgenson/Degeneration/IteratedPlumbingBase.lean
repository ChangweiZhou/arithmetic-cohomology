module

public import RequestProject.Jorgenson.Degeneration.GeometricPairOneNode
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusSpinShift
public import RequestProject.Jorgenson.Degeneration.PlumbingConnected

/-!
# Iterated plumbing: a plumbing fibre is again a plumbing base

The base `X` carries, besides the marked pair `B` used by the first plumbing, a *reserved* pair
`R` of marked charts (themselves a `BaseCharts X`), sitting at indices `r₁, r₂` of the finite
atlas `S`, whose domains are disjoint from those of `B`. The reserved charts then lie in the
smaller (metric) exterior of the first plumbing, so they are unchanged by it.

* `secondLevelCharts B τ S Rv : BaseCharts (Fiber B τ)`: the reserved pair read on the fibre;
  its charts are literally the differential-atlas charts `differentialChart B τ S (inl rᵢ)`.
  All `BaseCharts` fields are proved; `secondLevel_first_mem_maximalAtlas` etc.
* `fibreBaseMetric`: the grafted metric of the first plumbing read on all charts of the fibre's
  maximal atlas (an `AtlasMetric (baseMetricChart (X := Fiber B τ))`), and
  `fibreBaseMetric_secondLevel_first`: on the second-level marked disks it is the base metric of
  `X` on the reserved disks.
* `secondLevel_matchedMarkedDisks`: matched reserved disks on two bases give
  `MatchedMarkedDisks` at the second level (same-rate pairs at the second level).
* The double plumbing `Fiber (secondLevelCharts B τ S Rv) τ'` is compact, Hausdorff, connected,
  a complex manifold with a finite holomorphic atlas and spin atlas.
* `fibreAsBase_eq_fibreSurface`: the fibre as a `GeometricSurface` *base* (`baseSurface`) is
  literally the fibre `GeometricSurface` (`fibreSurface`) when the period data agree.

The charted-space structure of a fibre is Codex's `fiberChartedSpace` (made a local instance
here); its manifold structure is `fiber_isManifold`, supplied by `letI`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.IteratedPlumbing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry

attribute [local instance] fiberChartedSpace

/-! ### Reserved charts -/

/-- A second pair of marked charts on the base, at indices `r₁ r₂` of the finite atlas `S`,
with domains disjoint from those of the first marked pair `B`. Together with `B` these are four
marked charts with pairwise disjoint domains. -/
structure ReservedCharts {X : Type} [TopologicalSpace X] (B : BaseCharts X)
    (S : FiniteHolAtlas X) where
  R : BaseCharts X
  r₁ : S.ι
  r₂ : S.ι
  hr₁ : S.chart r₁ = R.first
  hr₂ : S.chart r₂ = R.second
  first_first : Disjoint R.first.source B.first.source
  first_second : Disjoint R.first.source B.second.source
  second_first : Disjoint R.second.source B.first.source
  second_second : Disjoint R.second.source B.second.source

section FirstLevel

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

/-- A chart whose domain avoids both marked domains lies in the metric exterior. -/
theorem source_subset_metricExterior (B : BaseCharts X) (c : OpenPartialHomeomorph X ℂ)
    (h₁ : Disjoint c.source B.first.source) (h₂ : Disjoint c.source B.second.source) :
    c.source ⊆ (B.metricExterior : Set X) := by
  intro x hx
  rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact Set.disjoint_left.mp h₁ hx (B.first.map_target (half_disk_subset B.first_disk hz))
  · exact Set.disjoint_left.mp h₂ hx (B.second.map_target (half_disk_subset B.second_disk hz))

theorem source_subset_exterior (B : BaseCharts X) (c : OpenPartialHomeomorph X ℂ)
    (h₁ : Disjoint c.source B.first.source) (h₂ : Disjoint c.source B.second.source) :
    c.source ⊆ (B.exterior : Set X) :=
  (source_subset_metricExterior B c h₁ h₂).trans (metricExterior_subset B)

variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)

theorem differentialChart_inl_source (k : S.ι) :
    (differentialChart B τ S (Sum.inl k)).source =
      exteriorInclusion B τ '' (Subtype.val ⁻¹' (S.chart k).source) := by
  change (((S.chart k).subtypeRestr B.exterior_nonempty).lift_openEmbedding
    (exterior_openEmbedding B τ)).source = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.subtypeRestr_source]

/-- If the domain of `S.chart k` lies in the exterior, the lifted chart has the full target. -/
theorem differentialChart_inl_target (k : S.ι) (hk : (S.chart k).source ⊆ (B.exterior : Set X)) :
    (differentialChart B τ S (Sum.inl k)).target = (S.chart k).target := by
  change (((S.chart k).subtypeRestr B.exterior_nonempty).lift_openEmbedding
    (exterior_openEmbedding B τ)).target = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_target]
  apply Set.Subset.antisymm
  · exact (S.chart k).subtypeRestr_target_subset B.exterior_nonempty
  · intro w hw
    have := (S.chart k).map_subtype_source B.exterior_nonempty
      (x := ⟨(S.chart k).symm w, hk ((S.chart k).map_target hw)⟩) ((S.chart k).map_target hw)
    simpa [(S.chart k).right_inv hw] using this

variable {B S}

/-- **The second-level marked charts.** The reserved pair of `X`, read on the plumbing fibre
`Fiber B τ` through its exterior; these are the differential-atlas charts at `inl rᵢ`. -/
def secondLevelCharts (Rv : ReservedCharts B S) : BaseCharts (Fiber B τ) where
  first := differentialChart B τ S (Sum.inl Rv.r₁)
  second := differentialChart B τ S (Sum.inl Rv.r₂)
  first_disk := by
    rw [differentialChart_inl_target B τ S Rv.r₁ (by
      rw [Rv.hr₁]; exact source_subset_exterior B _ Rv.first_first Rv.first_second), Rv.hr₁]
    exact Rv.R.first_disk
  second_disk := by
    rw [differentialChart_inl_target B τ S Rv.r₂ (by
      rw [Rv.hr₂]; exact source_subset_exterior B _ Rv.second_first Rv.second_second), Rv.hr₂]
    exact Rv.R.second_disk
  disjoint := by
    rw [differentialChart_inl_source, differentialChart_inl_source,
      Set.disjoint_image_iff (exterior_openEmbedding B τ).injective, Rv.hr₁, Rv.hr₂]
    exact Rv.R.disjoint.preimage _

theorem secondLevelCharts_first (Rv : ReservedCharts B S) :
    (secondLevelCharts τ Rv).first = differentialChart B τ S (Sum.inl Rv.r₁) := rfl

theorem secondLevelCharts_second (Rv : ReservedCharts B S) :
    (secondLevelCharts τ Rv).second = differentialChart B τ S (Sum.inl Rv.r₂) := rfl

/-- The new marked charts are disjoint from the neck of the first plumbing. -/
theorem secondLevel_first_disjoint_neck (Rv : ReservedCharts B S) :
    Disjoint (secondLevelCharts τ Rv).first.source (Set.range (neckInclusion B τ)) := by
  rw [secondLevelCharts_first, differentialChart_inl_source, Rv.hr₁]
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨z, hz⟩
  have h := (OpenGluing.left_eq_right (overlap B τ) x z).mp hz.symm
  rw [overlap_source] at h
  rcases h.1 with h1 | h1
  · exact Set.disjoint_left.mp Rv.first_first hx (firstBranch_source B τ x h1).1
  · exact Set.disjoint_left.mp Rv.first_second hx (secondBranch_source B τ x h1).1

theorem secondLevel_second_disjoint_neck (Rv : ReservedCharts B S) :
    Disjoint (secondLevelCharts τ Rv).second.source (Set.range (neckInclusion B τ)) := by
  rw [secondLevelCharts_second, differentialChart_inl_source, Rv.hr₂]
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨z, hz⟩
  have h := (OpenGluing.left_eq_right (overlap B τ) x z).mp hz.symm
  rw [overlap_source] at h
  rcases h.1 with h1 | h1
  · exact Set.disjoint_left.mp Rv.second_first hx (firstBranch_source B τ x h1).1
  · exact Set.disjoint_left.mp Rv.second_second hx (secondBranch_source B τ x h1).1

/-- The new marked charts avoid the old marked chart domains (read in the exterior). -/
theorem secondLevel_disjoint_oldCharts (Rv : ReservedCharts B S) :
    Disjoint (secondLevelCharts τ Rv).first.source
        (exteriorInclusion B τ '' (Subtype.val ⁻¹' (B.first.source ∪ B.second.source))) ∧
      Disjoint (secondLevelCharts τ Rv).second.source
        (exteriorInclusion B τ '' (Subtype.val ⁻¹' (B.first.source ∪ B.second.source))) := by
  rw [secondLevelCharts_first, secondLevelCharts_second, differentialChart_inl_source,
    differentialChart_inl_source, Set.disjoint_image_iff (exterior_openEmbedding B τ).injective,
    Set.disjoint_image_iff (exterior_openEmbedding B τ).injective, Rv.hr₁, Rv.hr₂]
  exact ⟨(Disjoint.union_right Rv.first_first Rv.first_second).preimage _,
    (Disjoint.union_right Rv.second_first Rv.second_second).preimage _⟩

end FirstLevel

/-! ### Maximal-atlas membership on the fibre -/

theorem ReservedCharts.first_mem {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {B : BaseCharts X} {S : FiniteHolAtlas X}
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) (Rv : ReservedCharts B S) :
    Rv.R.first ∈ complexGroupoid.maximalAtlas X := Rv.hr₁ ▸ hcharts Rv.r₁

theorem ReservedCharts.second_mem {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {B : BaseCharts X} {S : FiniteHolAtlas X}
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X) (Rv : ReservedCharts B S) :
    Rv.R.second ∈ complexGroupoid.maximalAtlas X := Rv.hr₂ ▸ hcharts Rv.r₂

section Atlas

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
  (B : BaseCharts X) (τ : Parameter)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
include hfirst hsecond

theorem neckChart_mem_maximalAtlas :
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
      (neck_openEmbedding B τ) ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
  letI := fiber_isManifold B τ hfirst hsecond
  exact complexGroupoid.subset_maximalAtlas (Set.mem_range_self (Sum.inr ()))

/-- Every chart of the grafted-metric atlas of the fibre is in the fibre's maximal atlas. -/
theorem fibre_metricChart_mem_maximalAtlas (i : BaseMetricIndex X ⊕ Unit) :
    metricChart B τ i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
  letI := fiber_isManifold B τ hfirst hsecond
  cases i with
  | inl i =>
    exact OpenGluing.lifted_subtype_mem_maximalAtlas complexGroupoid (metricExterior_subset B)
      B.metricExterior_nonempty B.exterior_nonempty (exterior_openEmbedding B τ) i.val
      (lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond i.val i.property)
  | inr u => exact neckChart_mem_maximalAtlas B τ hfirst hsecond

variable (S : FiniteHolAtlas X) (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
include hcharts

/-- Every chart of Codex's differential atlas of the fibre is in the fibre's maximal atlas. -/
theorem differentialChart_mem_maximalAtlas (i : S.ι ⊕ Unit) :
    differentialChart B τ S i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
  cases i with
  | inl i => exact lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond (S.chart i) (hcharts i)
  | inr u => exact neckChart_mem_maximalAtlas B τ hfirst hsecond

/-- The fibre's finite atlas (as a base): Codex's differential atlas, all of whose charts are
in the maximal atlas. -/
theorem plumbingDifferentialAtlas_charts :
    ∀ i, (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart i ∈
      complexGroupoid.maximalAtlas (Fiber B τ) :=
  differentialChart_mem_maximalAtlas B τ hfirst hsecond S hcharts

variable {B S}

/-- **The new marked charts are in the fibre's maximal atlas.** -/
theorem secondLevel_first_mem_maximalAtlas (Rv : ReservedCharts B S) :
    (secondLevelCharts τ Rv).first ∈ complexGroupoid.maximalAtlas (Fiber B τ) :=
  differentialChart_mem_maximalAtlas B τ hfirst hsecond S hcharts (Sum.inl Rv.r₁)

theorem secondLevel_second_mem_maximalAtlas (Rv : ReservedCharts B S) :
    (secondLevelCharts τ Rv).second ∈ complexGroupoid.maximalAtlas (Fiber B τ) :=
  differentialChart_mem_maximalAtlas B τ hfirst hsecond S hcharts (Sum.inl Rv.r₂)

end Atlas

/-! ### The background metric of the fibre as a base -/

section Metric

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
  (B : BaseCharts X) (τ : Parameter)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
include hfirst hsecond

theorem fibreBase_mixed_holomorphic :
    ∀ i j, transition (Sum.elim (metricChart B τ) (baseMetricChart (X := Fiber B τ))) i j ∈
      complexGroupoid := by
  letI := fiber_isManifold B τ hfirst hsecond
  have hall : ∀ i, Sum.elim (metricChart B τ) (baseMetricChart (X := Fiber B τ)) i ∈
      complexGroupoid.maximalAtlas (Fiber B τ) := by
    rintro (i | i)
    · exact fibre_metricChart_mem_maximalAtlas B τ hfirst hsecond i
    · exact i.property
  intro i j
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hall i) (hall j)

/-- **The background metric of the fibre as a base**: the grafted metric of the first plumbing,
read on every chart of the fibre's maximal atlas. -/
def fibreBaseMetric (A : AtlasMetric (baseMetricChart (X := X))) :
    AtlasMetric (baseMetricChart (X := Fiber B τ)) :=
  (graftedMetric B τ hfirst hsecond A).rechart baseMetricChart
    (fibreBase_mixed_holomorphic B τ hfirst hsecond)
    (fun p => ⟨⟨chartAt ℂ p, by
      letI := fiber_isManifold B τ hfirst hsecond
      exact complexGroupoid.chart_mem_maximalAtlas p⟩, mem_chart_source ℂ p⟩)

variable (S : FiniteHolAtlas X) (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
include hcharts

/-- On Codex's differential charts, `fibreBaseMetric` is Codex's `plumbingSpinAtlasMetric`
(definitionally: both read the same grafted metric in the same chart). -/
theorem fibreBaseMetric_differentialChart (A : AtlasMetric (baseMetricChart (X := X)))
    (i : S.ι ⊕ Unit) (z : ℂ) :
    (fibreBaseMetric B τ hfirst hsecond A).weight
        ⟨differentialChart B τ S i, differentialChart_mem_maximalAtlas B τ hfirst hsecond S hcharts i⟩ z =
      (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight i z := rfl

/-- On an exterior chart of `S` whose domain avoids the marked domains, the fibre metric is the
base metric. -/
theorem fibreBaseMetric_reserved [CompactSpace X] (A : AtlasMetric (baseMetricChart (X := X)))
    (k : S.ι) (hk₁ : Disjoint (S.chart k).source B.first.source)
    (hk₂ : Disjoint (S.chart k).source B.second.source) {z : ℂ} (hz : z ∈ (S.chart k).target) :
    (fibreBaseMetric B τ hfirst hsecond A).weight
        ⟨differentialChart B τ S (Sum.inl k),
          differentialChart_mem_maximalAtlas B τ hfirst hsecond S hcharts (Sum.inl k)⟩ z =
      A.weight ⟨S.chart k, hcharts k⟩ z := by
  rw [fibreBaseMetric_differentialChart]
  exact ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus.plumbingSpinAtlasMetric_exterior_weight
    B τ S hcharts A hfirst hsecond k
    ⟨hz, source_subset_metricExterior B _ hk₁ hk₂ ((S.chart k).map_target hz)⟩

variable {B S}

/-- **The fibre metric on the second-level first marked disk** is the base metric on the first
reserved disk. -/
theorem fibreBaseMetric_secondLevel_first [CompactSpace X]
    (A : AtlasMetric (baseMetricChart (X := X))) (Rv : ReservedCharts B S) {z : ℂ}
    (hz : z ∈ Rv.R.first.target) :
    (fibreBaseMetric B τ hfirst hsecond A).weight
        ⟨(secondLevelCharts τ Rv).first,
          secondLevel_first_mem_maximalAtlas τ hfirst hsecond hcharts Rv⟩ z =
      A.weight ⟨Rv.R.first, Rv.first_mem hcharts⟩ z := by
  have h := fibreBaseMetric_reserved B τ hfirst hsecond S hcharts A Rv.r₁
    (Rv.hr₁ ▸ Rv.first_first) (Rv.hr₁ ▸ Rv.first_second) (z := z) (Rv.hr₁ ▸ hz)
  have he : (⟨S.chart Rv.r₁, hcharts Rv.r₁⟩ : BaseMetricIndex X) =
      ⟨Rv.R.first, Rv.first_mem hcharts⟩ := Subtype.ext Rv.hr₁
  rw [he] at h
  exact h

theorem fibreBaseMetric_secondLevel_second [CompactSpace X]
    (A : AtlasMetric (baseMetricChart (X := X))) (Rv : ReservedCharts B S) {z : ℂ}
    (hz : z ∈ Rv.R.second.target) :
    (fibreBaseMetric B τ hfirst hsecond A).weight
        ⟨(secondLevelCharts τ Rv).second,
          secondLevel_second_mem_maximalAtlas τ hfirst hsecond hcharts Rv⟩ z =
      A.weight ⟨Rv.R.second, Rv.second_mem hcharts⟩ z := by
  have h := fibreBaseMetric_reserved B τ hfirst hsecond S hcharts A Rv.r₂
    (Rv.hr₂ ▸ Rv.second_first) (Rv.hr₂ ▸ Rv.second_second) (z := z) (Rv.hr₂ ▸ hz)
  have he : (⟨S.chart Rv.r₂, hcharts Rv.r₂⟩ : BaseMetricIndex X) =
      ⟨Rv.R.second, Rv.second_mem hcharts⟩ := Subtype.ext Rv.hr₂
  rw [he] at h
  exact h

end Metric

/-! ### Same-rate pairs at the second level: matched marked disks -/

section Matched

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {B₁ : BaseCharts X₁} {S₁ : FiniteHolAtlas X₁}
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
  (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁))) (Rv₁ : ReservedCharts B₁ S₁) (τ₁ : Parameter)

/-- **Matched second-level disks, two first-level fibres.** If the reserved disks of two bases
carry the same metric, then the second-level marked disks of the two fibres (used as bases)
carry the same metric: `MatchedMarkedDisks` holds at the second level, so same-rate pairs exist
there. -/
theorem secondLevel_matchedMarkedDisks
    {B₀ : BaseCharts X₀} {S₀ : FiniteHolAtlas X₀}
    (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
    (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (A₀ : AtlasMetric (baseMetricChart (X := X₀))) (Rv₀ : ReservedCharts B₀ S₀) (τ₀ : Parameter)
    (hm : CitedInputs.MatchedMarkedDisks Rv₁.R (Rv₁.first_mem hcharts₁) (Rv₁.second_mem hcharts₁)
      A₁ Rv₀.R (Rv₀.first_mem hcharts₀) (Rv₀.second_mem hcharts₀) A₀) :
    letI := fiber_isManifold B₁ τ₁ hfirst₁ hsecond₁
    letI := fiber_isManifold B₀ τ₀ hfirst₀ hsecond₀
    CitedInputs.MatchedMarkedDisks (secondLevelCharts τ₁ Rv₁)
      (secondLevel_first_mem_maximalAtlas τ₁ hfirst₁ hsecond₁ hcharts₁ Rv₁)
      (secondLevel_second_mem_maximalAtlas τ₁ hfirst₁ hsecond₁ hcharts₁ Rv₁)
      (fibreBaseMetric B₁ τ₁ hfirst₁ hsecond₁ A₁)
      (secondLevelCharts τ₀ Rv₀)
      (secondLevel_first_mem_maximalAtlas τ₀ hfirst₀ hsecond₀ hcharts₀ Rv₀)
      (secondLevel_second_mem_maximalAtlas τ₀ hfirst₀ hsecond₀ hcharts₀ Rv₀)
      (fibreBaseMetric B₀ τ₀ hfirst₀ hsecond₀ A₀) := by
  intro z hz
  rw [fibreBaseMetric_secondLevel_first τ₁ hfirst₁ hsecond₁ hcharts₁ A₁ Rv₁ (Rv₁.R.first_disk hz),
    fibreBaseMetric_secondLevel_first τ₀ hfirst₀ hsecond₀ hcharts₀ A₀ Rv₀ (Rv₀.R.first_disk hz),
    fibreBaseMetric_secondLevel_second τ₁ hfirst₁ hsecond₁ hcharts₁ A₁ Rv₁
      (Rv₁.R.second_disk hz),
    fibreBaseMetric_secondLevel_second τ₀ hfirst₀ hsecond₀ hcharts₀ A₀ Rv₀
      (Rv₀.R.second_disk hz)]
  exact hm z hz

/-- **Matched second-level disks, fibre against a plain base.** If the reserved disks of `X₁`
carry the same metric as the marked disks `B₀` of `X₀`, the second-level marked disks of
`Fiber B₁ τ₁` are matched with `B₀`. -/
theorem secondLevel_matchedMarkedDisks_base
    (B₀ : BaseCharts X₀) (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
    (hm : CitedInputs.MatchedMarkedDisks Rv₁.R (Rv₁.first_mem hcharts₁) (Rv₁.second_mem hcharts₁)
      A₁ B₀ hfirst₀ hsecond₀ A₀) :
    letI := fiber_isManifold B₁ τ₁ hfirst₁ hsecond₁
    CitedInputs.MatchedMarkedDisks (secondLevelCharts τ₁ Rv₁)
      (secondLevel_first_mem_maximalAtlas τ₁ hfirst₁ hsecond₁ hcharts₁ Rv₁)
      (secondLevel_second_mem_maximalAtlas τ₁ hfirst₁ hsecond₁ hcharts₁ Rv₁)
      (fibreBaseMetric B₁ τ₁ hfirst₁ hsecond₁ A₁) B₀ hfirst₀ hsecond₀ A₀ := by
  intro z hz
  rw [fibreBaseMetric_secondLevel_first τ₁ hfirst₁ hsecond₁ hcharts₁ A₁ Rv₁ (Rv₁.R.first_disk hz),
    fibreBaseMetric_secondLevel_second τ₁ hfirst₁ hsecond₁ hcharts₁ A₁ Rv₁
      (Rv₁.R.second_disk hz)]
  exact hm z hz

end Matched

/-! ### The double plumbing -/

section SecondLevel

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
  {B : BaseCharts X} (τ : Parameter) {S : FiniteHolAtlas X}
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (Rv : ReservedCharts B S) (τ' : Parameter)

theorem doubleFiber_t2 : T2Space (Fiber (secondLevelCharts τ Rv) τ') := inferInstance

theorem doubleFiber_compact [CompactSpace X] : CompactSpace (Fiber (secondLevelCharts τ Rv) τ') :=
  inferInstance

theorem doubleFiber_connected [PreconnectedSpace X] :
    ConnectedSpace (Fiber (secondLevelCharts τ Rv) τ') := inferInstance

theorem doubleFiber_secondCountable [CompactSpace X] :
    SecondCountableTopology (Fiber (secondLevelCharts τ Rv) τ') :=
  fiberSecondCountable _ τ'

include hfirst hsecond hcharts in
/-- The double plumbing is a complex manifold (Codex's `fiber_isManifold` at the second level). -/
theorem doubleFiber_isManifold :
    IsManifold complexModel ∞ (Fiber (secondLevelCharts τ Rv) τ') := by
  letI := fiber_isManifold B τ hfirst hsecond
  exact fiber_isManifold _ τ' (secondLevel_first_mem_maximalAtlas τ hfirst hsecond hcharts Rv)
    (secondLevel_second_mem_maximalAtlas τ hfirst hsecond hcharts Rv)

/-- The finite holomorphic (differential) atlas of the double plumbing: Codex's
`plumbingDifferentialAtlas` with base `Fiber B τ` and base atlas the first-level one. -/
def doubleFiberAtlas : FiniteHolAtlas (Fiber (secondLevelCharts τ Rv) τ') :=
  plumbingDifferentialAtlas (secondLevelCharts τ Rv) τ'
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingDifferentialAtlas_charts B τ hfirst hsecond S hcharts)
    (secondLevel_first_mem_maximalAtlas τ hfirst hsecond hcharts Rv)
    (secondLevel_second_mem_maximalAtlas τ hfirst hsecond hcharts Rv)

/-- The finite plumbing atlas of the double plumbing (Codex's `finitePlumbingAtlas`, index
`(S.ι ⊕ Unit) ⊕ Unit` independent of `τ, τ'`). -/
def doubleFinitePlumbingAtlas : FiniteHolAtlas (Fiber (secondLevelCharts τ Rv) τ') :=
  letI := fiber_isManifold B τ hfirst hsecond
  finitePlumbingAtlas (secondLevelCharts τ Rv) τ'
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingDifferentialAtlas_charts B τ hfirst hsecond S hcharts)
    (secondLevel_first_mem_maximalAtlas τ hfirst hsecond hcharts Rv)
    (secondLevel_second_mem_maximalAtlas τ hfirst hsecond hcharts Rv)

theorem doubleFiberAtlas_charts :
    ∀ i, (doubleFiberAtlas τ hfirst hsecond hcharts Rv τ').chart i ∈
      complexGroupoid.maximalAtlas (Fiber (secondLevelCharts τ Rv) τ') := by
  letI := fiber_isManifold B τ hfirst hsecond
  exact plumbingDifferentialAtlas_charts (secondLevelCharts τ Rv) τ'
    (secondLevel_first_mem_maximalAtlas τ hfirst hsecond hcharts Rv)
    (secondLevel_second_mem_maximalAtlas τ hfirst hsecond hcharts Rv) _
    (plumbingDifferentialAtlas_charts B τ hfirst hsecond S hcharts)

/-- The background metric of the double plumbing: the second-level grafted metric of the
first-level grafted metric. -/
def doubleFiberMetric (A : AtlasMetric (baseMetricChart (X := X))) :
    AtlasMetric (doubleFiberAtlas τ hfirst hsecond hcharts Rv τ').chart :=
  letI := fiber_isManifold B τ hfirst hsecond
  plumbingSpinAtlasMetric (secondLevelCharts τ Rv) τ'
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (plumbingDifferentialAtlas_charts B τ hfirst hsecond S hcharts)
    (secondLevel_first_mem_maximalAtlas τ hfirst hsecond hcharts Rv)
    (secondLevel_second_mem_maximalAtlas τ hfirst hsecond hcharts Rv)
    (fibreBaseMetric B τ hfirst hsecond A)

end SecondLevel

/-! ### Spin data and `GeometricSurface`s -/

section Spin

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
  {B : BaseCharts X} (τ : Parameter) {S : FiniteHolAtlas X} (Q : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (Rv : ReservedCharts B S) (τ' : Parameter)

/-- Spin data of the fibre as a base: Codex's `plumbingSpinAtlas`. -/
def fibreSpin : SpinAtlas (plumbingDifferentialAtlas B τ S hcharts
    (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)) :=
  plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts

/-- Spin data of the double plumbing: Codex's `plumbingSpinAtlas` at the second level, with the
second-level marked indices `inl r₁, inl r₂` (marked by `rfl`). -/
def doubleFiberSpin : SpinAtlas (doubleFiberAtlas τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)
    hcharts Rv τ') :=
  plumbingSpinAtlas (secondLevelCharts τ Rv) τ'
    (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (fibreSpin τ Q e₁ e₂ he₁ he₂ hcharts) (Sum.inl Rv.r₁) (Sum.inl Rv.r₂) rfl rfl
    (plumbingDifferentialAtlas_charts B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) S hcharts)

variable [CompactSpace X] (A : AtlasMetric (baseMetricChart (X := X)))
  {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ)

open GeometricPair in
/-- **The fibre used as a base**, as a `GeometricSurface` (`baseSurface` with the differential
atlas, the plumbing spin atlas and `fibreBaseMetric`). -/
def fibreAsBase : GeometricSurface :=
  letI := fiber_isManifold B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)
  baseSurface (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (fibreSpin τ Q e₁ e₂ he₁ he₂ hcharts)
    (plumbingDifferentialAtlas_charts B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) S hcharts)
    (fibreBaseMetric B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) Ω α β

open GeometricPair in
/-- **A fibre is literally an admissible base**: the fibre as a base surface is the fibre
surface of `GeometricPairOneNode` (same atlas, spin atlas and metric), by `rfl`. -/
theorem fibreAsBase_eq_fibreSurface :
    fibreAsBase τ Q e₁ e₂ he₁ he₂ hcharts A Ω α β =
      fibreSurface B τ S Q e₁ e₂ he₁ he₂ hcharts A Ω α β := rfl

open GeometricPair in
/-- **The genus-(g+2) double plumbing** `Fiber (secondLevelCharts τ Rv) τ'` as a
`GeometricSurface`: `fibreSurface` with base the first-level fibre. -/
def doubleFibreSurface {κ : Type} [Fintype κ] [DecidableEq κ] (Ω' : Matrix κ κ ℂ)
    (α' β' : κ → ℝ) : GeometricSurface :=
  letI := fiber_isManifold B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)
  fibreSurface (secondLevelCharts τ Rv) τ'
    (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂))
    (fibreSpin τ Q e₁ e₂ he₁ he₂ hcharts) (Sum.inl Rv.r₁) (Sum.inl Rv.r₂) rfl rfl
    (plumbingDifferentialAtlas_charts B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) S hcharts)
    (fibreBaseMetric B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) Ω' α' β'

end Spin

/-! ### The closure pair: the genus-(g+1) member of a geometric pair as the base of the next pair

Given a geometric pair `p` whose genus-g₁ base `X` (data `p.B₁, p.S₁, …`) has reserved charts
`Rv` with the same metric as the marked disks, the fibre `Fiber p.B₁ (p.τ n₀)` (the genus-g₁
surface `p.fibre₁ … n₀`) is the genus-(g₁) base of a new geometric pair `closurePair`, whose
genus-(g₁ + 1) family consists of double plumbings and whose genus-g₁ family is *literally*
`p.fibre₁` (same base `X`, same marked charts, same parameters `p.τ`). -/

section Closure

open GeometricPair

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X X₀ ι₁ ι₀) (Rv : ReservedCharts p.B₁ p.S₁) (n₀ : ℕ)
  (hm : CitedInputs.MatchedMarkedDisks Rv.R (Rv.first_mem p.hcharts₁) (Rv.second_mem p.hcharts₁)
    p.A₁ p.B₁ p.hfirst₁ p.hsecond₁ p.A₁)
  (baseα baseβ : ι₁ ⊕ Unit → ℝ) (fibreα fibreβ : (ι₁ ⊕ Unit) ⊕ Unit → ℝ)

/-- The complex-manifold structure of the first-level fibres of `p` (Codex's
`fiber_isManifold`); a local instance in this section. -/
theorem pairFibreManifold (p : GeometricOneNodePair X X₀ ι₁ ι₀) (n₀ : ℕ) :
    IsManifold complexModel ∞ (Fiber p.B₁ (p.τ n₀)) :=
  fiber_isManifold p.B₁ (p.τ n₀) p.hfirst₁ p.hsecond₁

attribute [local instance] pairFibreManifold

/-- **The closure pair.** Member 1: base `Fiber p.B₁ (p.τ n₀)` with the second-level marked
charts, Codex's differential atlas, `fibreBaseMetric` and `plumbingSpinAtlas`. Member 0: the
genus-g₁ base data of `p`. Common parameters `p.τ`; matched disks from `hm`. -/
def closurePair : GeometricOneNodePair (Fiber p.B₁ (p.τ n₀)) X (ι₁ ⊕ Unit) ι₁ :=
  { B₁ := secondLevelCharts (p.τ n₀) Rv
    S₁ := plumbingDifferentialAtlas p.B₁ (p.τ n₀) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁
    hcharts₁ := plumbingDifferentialAtlas_charts p.B₁ (p.τ n₀) p.hfirst₁ p.hsecond₁ p.S₁ p.hcharts₁
    e₁₁ := Sum.inl Rv.r₁
    e₂₁ := Sum.inl Rv.r₂
    he₁₁ := rfl
    he₂₁ := rfl
    A₁ := fibreBaseMetric p.B₁ (p.τ n₀) p.hfirst₁ p.hsecond₁ p.A₁
    Q₁ := fibreSpin (p.τ n₀) p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁
    baseα₁ := baseα
    baseβ₁ := baseβ
    fibreα₁ := fibreα
    fibreβ₁ := fibreβ
    B₀ := p.B₁
    S₀ := p.S₁
    hcharts₀ := p.hcharts₁
    e₁₀ := p.e₁₁
    e₂₀ := p.e₂₁
    he₁₀ := p.he₁₁
    he₂₀ := p.he₂₁
    A₀ := p.A₁
    Q₀ := p.Q₁
    baseα₀ := p.baseα₁
    baseβ₀ := p.baseβ₁
    fibreα₀ := p.fibreα₁
    fibreβ₀ := p.fibreβ₁
    τ := p.τ
    τ_tendsto := p.τ_tendsto
    matched := secondLevel_matchedMarkedDisks_base p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ Rv
      (p.τ n₀) p.B₁ p.hfirst₁ p.hsecond₁ p.A₁ hm }

variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
  (N : Fay.NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P : Fay.FixedBPeriodData N r hr hr1) (k : ℕ)

/-- **The genus-g₁ family of the closure pair is the genus-g₁ family of `p`** (with the same
Fay data `N, P, k`), literally. -/
theorem closurePair_fibre₀ :
    (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).fibre₀ N P k = p.fibre₁ N P k := rfl

/-- `FamilyReparam` (with the identity reparametrization), the hypothesis shape of
`GenusLawCurves.genusTwo_of_closure`. -/
theorem closurePair_familyReparam :
    GenusLawCurves.FamilyReparam (p.fibre₁ N P k) atTop
      ((closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).fibre₀ N P k) atTop :=
  ⟨id, tendsto_id, Eventually.of_forall fun _ => rfl⟩

/-- **The genus-g₁ base of the closure pair is the fibre `p.fibre₁ … n₀`**, provided the
second-level Fay data `P'` has as fixed period matrix the B-period matrix of that fibre and the
characteristics are those of the fibre. -/
theorem closurePair_base₁ {r' : ℝ} {hr' : 1 / 4 < r'} {hr1' : r' < 1}
    (N' : Fay.NormalizedSeedCollection (ι := ι₁ ⊕ Unit)
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).B₁
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).S₁
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).e₁₁
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).e₂₁)
    (P' : Fay.FixedBPeriodData N' r' hr' hr1')
    (hP : P'.oldPeriodMatrix = p.period₁ N P k n₀)
    (hα : baseα = p.fibreα₁) (hβ : baseβ = p.fibreβ₁) :
    (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).base₁ N' P' = p.fibre₁ N P k n₀ := by
  subst hα hβ
  change fibreAsBase (p.τ n₀) p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁
    P'.oldPeriodMatrix p.fibreα₁ p.fibreβ₁ = _
  rw [hP, fibreAsBase_eq_fibreSurface]
  rfl

/-- The genus-(g₁ + 1) family of the closure pair consists of double plumbings. -/
theorem closurePair_fibre₁ {r' : ℝ} {hr' : 1 / 4 < r'} {hr1' : r' < 1}
    (N' : Fay.NormalizedSeedCollection (ι := ι₁ ⊕ Unit)
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).B₁
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).S₁
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).e₁₁
      (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).e₂₁)
    (P' : Fay.FixedBPeriodData N' r' hr' hr1') (k' : ℕ) (n : ℕ) :
    (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).fibre₁ N' P' k' n =
      doubleFibreSurface (p.τ n₀) p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ Rv (p.τ n) p.A₁
        ((closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).period₁ N' P' k' n) fibreα fibreβ :=
  rfl

section ClosureClause

open ArithCoh.Jorgenson.Theta

variable {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₀ : Fay.NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : Fay.FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)
  (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ)
  (hgenus : p.GenusData N P k N₀ P₀ k₀ genus g₁ g₀)
  (hτ₁ : ∀ n, N.parameter (n + k) = p.τ n)
  (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
  (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P.oldPeriodMatrix) x)
  (htheta₁ : 0 < thetaNormSq P.oldPeriodMatrix)
  (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
  (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix)
  (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
  (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift)
  {r' : ℝ} {hr' : 1 / 4 < r'} {hr1' : r' < 1}
  (N' : Fay.NormalizedSeedCollection (ι := ι₁ ⊕ Unit) (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).B₁ (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).S₁ (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).e₁₁ (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).e₂₁)
  (P' : Fay.FixedBPeriodData N' r' hr' hr1') (k' : ℕ) (h₁ h₀ : ℕ)
  (hgenus' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).GenusData N' P' k' N P k genus h₁ h₀)
  (hτ₁' : ∀ n, N'.parameter (n + k') = (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).τ n)
  (hτ₀' : ∀ n, N.parameter (n + k) = (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).τ n)
  (hpos₁' : ∀ x : ι₁ ⊕ Unit → ℝ, x ≠ 0 → 0 < quad (imMat P'.oldPeriodMatrix) x)
  (htheta₁' : 0 < thetaNormSq P'.oldPeriodMatrix)
  (hpos₀' : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P.oldPeriodMatrix) x)
  (htheta₀' : 0 < thetaNormSq P.oldPeriodMatrix)
  (hchar' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).CharacteristicMatching) (hzero' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).ZeroBaseCharacteristic)
  (hC3' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).C3) (hC4' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).C4) (hζO' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).ScalarZetaZeroShift)
  (hζS' : (closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).SpinZetaZeroShift)

/-- **The `hclose` clause of `GenusLawCurves.genusTwo_of_closure`, geometrically.** Let `pp` be
the `OneNodePair` produced from `p` and `qq` the one produced from the closure pair at `n₀`
(with member-0 Fay data equal to `p`'s member-1 Fay data `N, P, k`). Then `qq.B₁ = pp.F₁ n₀`
(given that the second-level fixed period matrix is the B-period matrix of that fibre and the
base characteristic is the fibre characteristic) and `qq.F₀` reparametrizes `pp.F₁`. -/
theorem closurePair_hclose (hP : P'.oldPeriodMatrix = p.period₁ N P k n₀)
    (hα : baseα = p.fibreα₁) (hβ : baseβ = p.fibreβ₁) :
    ((closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).toOneNodePair N' P' k' N P k genus h₁ h₀ hgenus' hτ₁' hτ₀' hpos₁'
        htheta₁' hpos₀' htheta₀' hchar' hzero' hC3' hC4' hζO' hζS').B₁ =
      (p.toOneNodePair N P k N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
        hchar hzero hC3 hC4 hζO hζS).F₁ n₀ ∧
    GenusLawCurves.FamilyReparam
      (p.toOneNodePair N P k N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
        hchar hzero hC3 hC4 hζO hζS).F₁
      (p.toOneNodePair N P k N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
        hchar hzero hC3 hC4 hζO hζS).L
      ((closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).toOneNodePair N' P' k' N P k genus h₁ h₀ hgenus' hτ₁' hτ₀' hpos₁'
        htheta₁' hpos₀' htheta₀' hchar' hzero' hC3' hC4' hζO' hζS').F₀
      ((closurePair p Rv n₀ hm baseα baseβ fibreα fibreβ).toOneNodePair N' P' k' N P k genus h₁ h₀ hgenus' hτ₁' hτ₀' hpos₁'
        htheta₁' hpos₀' htheta₀' hchar' hzero' hC3' hC4' hζO' hζS').L :=
  ⟨closurePair_base₁ p Rv n₀ hm baseα baseβ fibreα fibreβ N P k N' P' hP hα hβ,
    closurePair_familyReparam p Rv n₀ hm baseα baseβ fibreα fibreβ N P k⟩

end ClosureClause

end Closure

end ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
