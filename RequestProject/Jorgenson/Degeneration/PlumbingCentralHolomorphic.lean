module

public import RequestProject.Jorgenson.Degeneration.PlumbingCentralQuotient
public import RequestProject.Jorgenson.Degeneration.PlumbingTotalProjection
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Holomorphicity of the actual global central normalization map

The continuous normalization already constructed is read in the actual
complex atlas of the total space. In a marked disk its expression is z ↦
(z,0) or z ↦ (0,z); on the fixed exterior it is the slice at parameter zero.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter IsManifold
open scoped ContDiff Manifold

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

def normalizationToTotal (B : BaseCharts X) (x : X) : TotalSpace B := (centralNormalization B x).val

theorem totalChart_mem_maximalAtlas (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : B.exterior ⊕ Unit) :
    letI := totalChartedSpace B
    totalChart B i ∈ maximalAtlas nodeComplexModel ∞ (TotalSpace B) := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  apply (contDiffGroupoid ∞ nodeComplexModel).subset_maximalAtlas
  exact mem_range_self i

theorem normalizationToTotal_first_holomorphic (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := totalChartedSpace B
    ContMDiffOn complexModel nodeComplexModel ∞ (normalizationToTotal B) (coordinateDisk B.first) := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  let c := totalChart B (Sum.inr ())
  have hc : c ∈ maximalAtlas nodeComplexModel ∞ (TotalSpace B) :=
    totalChart_mem_maximalAtlas B hfirst hsecond (Sum.inr ())
  have hp : ContMDiffOn complexModel nodeComplexModel ∞ (fun x : X => (B.first x, (0 : ℂ)))
      (coordinateDisk B.first) := by
    exact ((contMDiffOn_of_mem_maximalAtlas hfirst).mono inter_subset_left).prodMk_space
      (contMDiffOn_const : ContMDiffOn complexModel complexModel ∞ (fun _ : X => (0 : ℂ))
        (coordinateDisk B.first))
  have hm : MapsTo (fun x : X => (B.first x, (0 : ℂ))) (coordinateDisk B.first) c.target := by
    intro x hx
    change (B.first x, (0 : ℂ)) ∈ (totalChart B (Sum.inr ())).target
    rw [totalChart, OpenPartialHomeomorph.lift_openEmbedding_target,
      Opens.openPartialHomeomorphSubtypeCoe_target]
    refine ⟨?_, by norm_num, by norm_num⟩
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hx.2
  have hcomp := (contMDiffOn_symm_of_mem_maximalAtlas hc).comp hp hm
  apply hcomp.congr
  intro x hx
  change (centralNormalization B x).val = c.symm (B.first x, (0 : ℂ))
  rw [centralNormalization_first B ⟨x, hx⟩]
  change totalNeckInclusion B _ = totalNeckInclusion B _
  apply congrArg (totalNeckInclusion B)
  apply Subtype.ext
  exact ((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv (hm hx)).symm

theorem normalizationToTotal_second_holomorphic (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := totalChartedSpace B
    ContMDiffOn complexModel nodeComplexModel ∞ (normalizationToTotal B) (coordinateDisk B.second) := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  let c := totalChart B (Sum.inr ())
  have hc : c ∈ maximalAtlas nodeComplexModel ∞ (TotalSpace B) :=
    totalChart_mem_maximalAtlas B hfirst hsecond (Sum.inr ())
  have hp : ContMDiffOn complexModel nodeComplexModel ∞ (fun x : X => ((0 : ℂ), B.second x))
      (coordinateDisk B.second) := by
    exact (contMDiffOn_const : ContMDiffOn complexModel complexModel ∞ (fun _ : X => (0 : ℂ))
      (coordinateDisk B.second)).prodMk_space ((contMDiffOn_of_mem_maximalAtlas hsecond).mono inter_subset_left)
  have hm : MapsTo (fun x : X => ((0 : ℂ), B.second x)) (coordinateDisk B.second) c.target := by
    intro x hx
    change ((0 : ℂ), B.second x) ∈ (totalChart B (Sum.inr ())).target
    rw [totalChart, OpenPartialHomeomorph.lift_openEmbedding_target,
      Opens.openPartialHomeomorphSubtypeCoe_target]
    refine ⟨by norm_num, ?_, by norm_num⟩
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hx.2
  have hcomp := (contMDiffOn_symm_of_mem_maximalAtlas hc).comp hp hm
  apply hcomp.congr
  intro x hx
  change (centralNormalization B x).val = c.symm ((0 : ℂ), B.second x)
  rw [centralNormalization_second B ⟨x, hx⟩]
  change totalNeckInclusion B _ = totalNeckInclusion B _
  apply congrArg (totalNeckInclusion B)
  apply Subtype.ext
  exact ((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv (hm hx)).symm

theorem normalizationToTotal_exterior_holomorphicAt (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) {x : X} (hx : x ∈ B.exterior) :
    letI := totalChartedSpace B
    ContMDiffAt complexModel nodeComplexModel ∞ (normalizationToTotal B) x := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  let c := chartAt ℂ x
  let d := totalChart B (Sum.inl ⟨x, hx⟩)
  have hc : c ∈ complexGroupoid.maximalAtlas X := complexGroupoid.chart_mem_maximalAtlas x
  have hd : d ∈ maximalAtlas nodeComplexModel ∞ (TotalSpace B) :=
    totalChart_mem_maximalAtlas B hfirst hsecond (Sum.inl ⟨x, hx⟩)
  have hp : ContMDiffAt complexModel nodeComplexModel ∞ (fun y : X => (c y, (0 : ℂ))) x := by
    exact (contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source ℂ x)).prodMk_space
      (contMDiffAt_const : ContMDiffAt complexModel complexModel ∞ (fun _ : X => (0 : ℂ)) x)
  have hraw : (⟨x, hx⟩, nodeZero) ∈ (totalBaseChart B c).source := by
    change (⟨x, hx⟩ : B.exterior) ∈ (c.subtypeRestr B.exterior_nonempty).source ∧ nodeZero ∈ univ
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨mem_chart_source ℂ x, mem_univ _⟩
  have ht : (c x, (0 : ℂ)) ∈ d.target := (totalBaseChart B c).map_source hraw
  have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas hd ht).comp x hp
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [B.exterior.isOpen.mem_nhds hx, c.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hyc
  change (centralNormalization B y).val = d.symm (c y, 0)
  rw [centralNormalization_exterior B ⟨y, hy⟩]
  change totalExteriorInclusion B (⟨y, hy⟩, nodeZero) = d.symm (c y, 0)
  have hs : totalExteriorInclusion B (⟨y, hy⟩, nodeZero) ∈ d.source := by
    change totalExteriorInclusion B (⟨y, hy⟩, nodeZero) ∈
      ((totalBaseChart B c).lift_openEmbedding (totalExterior_openEmbedding B)).source
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨(⟨y, hy⟩, nodeZero), ?_, rfl⟩
    change (⟨y, hy⟩ : B.exterior) ∈ (c.subtypeRestr B.exterior_nonempty).source ∧ nodeZero ∈ univ
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨hyc, mem_univ _⟩
  have hv : d (totalExteriorInclusion B (⟨y, hy⟩, nodeZero)) = (c y, 0) :=
    (totalBaseChart B c).lift_openEmbedding_apply (totalExterior_openEmbedding B)
  rw [← hv]
  exact (d.left_inv hs).symm

/-- The actual normalization of the global central fiber is holomorphic
as a map from the fixed smooth complex curve into the total complex surface. -/
theorem normalizationToTotal_holomorphic (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := totalChartedSpace B
    ContMDiff complexModel nodeComplexModel ∞ (normalizationToTotal B) := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  have he : ContMDiffOn complexModel nodeComplexModel ∞ (normalizationToTotal B) B.exterior :=
    fun x hx => (normalizationToTotal_exterior_holomorphicAt B hfirst hsecond hx).contMDiffWithinAt
  have h1 := normalizationToTotal_first_holomorphic B hfirst hsecond
  have h2 := normalizationToTotal_second_holomorphic B hfirst hsecond
  rw [← contMDiffOn_univ, ← normalization_disk_cover B]
  exact (he.union_of_isOpen h1 B.exterior.isOpen (coordinateDisk B.first).isOpen).union_of_isOpen h2
    (B.exterior.isOpen.union (coordinateDisk B.first).isOpen) (coordinateDisk B.second).isOpen

end ArithCoh.Jorgenson.Degeneration.Plumbing
