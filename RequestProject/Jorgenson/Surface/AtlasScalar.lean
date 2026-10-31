module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothAreaDensity
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric

/-!
# Scalar (trivial-line) data on an abstract holomorphic atlas

Stage B of the port of the X_σ analytic stack. For any family of charts
`c : ι → OpenPartialHomeomorph M ℂ` covering a compact Hausdorff `M` with holomorphic
transitions (`transition c i j ∈ complexGroupoid`, Codex's convention), we build:
* the scalar line atlas `scalarLineAtlas c hcover hholo : LineAtlas M` (trivial cocycle
  `g_ij = 1` on overlaps);
* a finite smooth partition of unity subordinate to the charts
  (`exists_scalarFramePartition`), from Mathlib's `SmoothPartitionOfUnity` on the real smooth
  structure that the charts themselves define (no ambient manifold structure is needed);
* the unit Hermitian metric on the trivial line (`scalarUnitLineMetric`);
* the area density of any Codex `AtlasMetric` (`atlasMetricAreaDensity`).
These are exactly the inputs `(P, A, H)` of the ported global stack.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff Manifold
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Archimedean.AtlasPort

variable {M : Type} [TopologicalSpace M] {ι : Type}

theorem analyticOnNhd_of_mem_complexGroupoid {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ complexGroupoid) : AnalyticOnNhd ℂ e e.source :=
  ((groupoid_contDiff he).differentiableOn (by simp)).analyticOnNhd e.open_source

/-- The trivial line cocycle: one on the overlap, zero off it. -/
def scalarCoeff (c : ι → OpenPartialHomeomorph M ℂ) (i j : ι) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ ((c i).symm.trans (c j)).source then 1 else 0

theorem scalarCoeff_of_mem (c : ι → OpenPartialHomeomorph M ℂ) {i j : ι} {z : ℂ}
    (hz : z ∈ ((c i).symm.trans (c j)).source) : scalarCoeff c i j z = 1 := by
  classical
  simp only [scalarCoeff, if_pos hz]

theorem scalarCoeff_of_not_mem (c : ι → OpenPartialHomeomorph M ℂ) {i j : ι} {z : ℂ}
    (hz : z ∉ ((c i).symm.trans (c j)).source) : scalarCoeff c i j z = 0 := by
  classical
  simp only [scalarCoeff, if_neg hz]

/-- The scalar line atlas of a covering holomorphic chart family on a compact Hausdorff space. -/
def scalarLineAtlas [CompactSpace M] [T2Space M] (c : ι → OpenPartialHomeomorph M ℂ)
    (hcover : ∀ p : M, ∃ i, p ∈ (c i).source)
    (hholo : ∀ i j, transition c i j ∈ complexGroupoid) : LineAtlas M where
  ι := ι
  chart := c
  cover := hcover
  transition_analytic i j := analyticOnNhd_of_mem_complexGroupoid (hholo i j)
  coeff := scalarCoeff c
  coeff_zero i j z hz := scalarCoeff_of_not_mem c hz
  coeff_analytic i j := by
    intro z hz
    apply (analyticAt_const (v := (1 : ℂ))).congr
    filter_upwards [((c i).symm.trans (c j)).open_source.mem_nhds hz] with w hw
    exact (scalarCoeff_of_mem c hw).symm
  coeff_self i z hz := scalarCoeff_of_mem c ⟨hz, (c i).map_target hz⟩
  coeff_comp i j k z hij hik := by
    have hjk : ((c i).symm.trans (c j)) z ∈ ((c j).symm.trans (c k)).source := by
      refine ⟨(c j).map_source hij.2, ?_⟩
      have h2 : (c i).symm z ∈ (c j).source := hij.2
      change (c j).symm ((c j) ((c i).symm z)) ∈ (c k).source
      rw [(c j).left_inv h2]
      exact hik
    rw [scalarCoeff_of_mem c hij, scalarCoeff_of_mem c hjk,
      scalarCoeff_of_mem c ⟨hij.1, hik⟩, one_mul]
  compact := inferInstance
  t2 := inferInstance

section Scalar

variable [CompactSpace M] [T2Space M] (c : ι → OpenPartialHomeomorph M ℂ)
  (hcover : ∀ p : M, ∃ i, p ∈ (c i).source)
  (hholo : ∀ i j, transition c i j ∈ complexGroupoid)

/-- The chart family as a charted space (atlas = the family itself). -/
def scalarChartedSpace : ChartedSpace ℂ M where
  atlas := Set.range c
  chartAt p := c (hcover p).choose
  mem_chart_source p := (hcover p).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

omit [CompactSpace M] [T2Space M] in
include hholo in
/-- Holomorphic transitions make the chart family a real smooth atlas. -/
theorem scalarChartedSpace_isManifold :
    letI := scalarChartedSpace c hcover
    IsManifold (modelWithCornersSelf ℝ ℂ) ∞ M := by
  letI := scalarChartedSpace c hcover
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ ℂ) ∞ M
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  have h := analyticOnNhd_of_mem_complexGroupoid (hholo i j)
  have hs := (h.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
    using hs

/-- A finite smooth partition of unity subordinate to the chart sources exists. -/
theorem exists_scalarFramePartition :
    Nonempty (ComplexFibreFiniteFramePartition (scalarLineAtlas c hcover hholo)) := by
  classical
  letI := scalarChartedSpace c hcover
  haveI := scalarChartedSpace_isManifold c hcover hholo
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (c i).source)
    (fun i => (c i).open_source) (fun p _ => Set.mem_iUnion.mpr (hcover p))
  have hscover : ∀ p : M, ∃ i ∈ s, p ∈ (c i).source := by
    intro p
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ p))
    obtain ⟨his, hp⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, his, hp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := modelWithCornersSelf ℝ ℂ) (M := M) (ι := s) (s := Set.univ) isClosed_univ
    (fun i : s => (c i.val).source) (fun i => (c i.val).open_source) (by
      intro p _
      obtain ⟨i, his, hp⟩ := hscover p
      exact Set.mem_iUnion.mpr ⟨⟨i, his⟩, hp⟩)
  refine ⟨⟨s, hscover, fun i => ρ i, ?_, fun i p => ρ.nonneg i p, ?_, hρ⟩⟩
  · intro i j
    have hc : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
        (c j).symm (c j).target :=
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := modelWithCornersSelf ℝ ℂ) (n := ∞)
          (Set.mem_range_self j))
    exact ((ρ i).contMDiff.comp_contMDiffOn hc).contDiffOn
  · intro p
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ p)

/-- A chosen finite subordinate smooth partition. -/
def scalarFramePartition : ComplexFibreFiniteFramePartition (scalarLineAtlas c hcover hholo) :=
  Classical.choice (exists_scalarFramePartition c hcover hholo)

/-- The unit Hermitian metric on the trivial line. -/
def scalarUnitLineMetric :
    ComplexFibreSmoothLineCoefficientMetric (scalarLineAtlas c hcover hholo) where
  weight _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := one_pos
  transition i j z hz := by
    have hjz : ((c i).symm.trans (c j)) z ∈ ((c j).symm.trans (c i)).source := by
      refine ⟨(c j).map_source hz.2, ?_⟩
      have h2 : (c i).symm z ∈ (c j).source := hz.2
      change (c j).symm ((c j) ((c i).symm z)) ∈ (c i).source
      rw [(c j).left_inv h2]
      exact (c i).map_target hz.1
    change (1 : ℝ) = Complex.normSq (scalarCoeff c j i (((c i).symm.trans (c j)) z)) * 1
    rw [scalarCoeff_of_mem c hjz, map_one, one_mul]

end Scalar

/-- The area density of a Codex conformal atlas metric, on its own scalar line atlas. -/
def atlasMetricAreaDensity [CompactSpace M] [T2Space M] {c : ι → OpenPartialHomeomorph M ℂ}
    (A : AtlasMetric c) :
    ComplexFibreSmoothAreaDensity (scalarLineAtlas c A.cover A.holomorphic) where
  weight := A.weight
  smooth := A.smooth
  positive := A.positive
  transition i j z hz := A.transform i j z hz

end ArithCoh.Archimedean.AtlasPort
