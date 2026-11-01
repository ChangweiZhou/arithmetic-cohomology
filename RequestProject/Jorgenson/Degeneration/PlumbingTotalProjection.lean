module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalHolomorphic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Holomorphicity of the actual smoothing projection

The quotient projection is the second coordinate in each exterior product
chart and the product zw in the node chart. These are proved identities
for the constructed projection, not hypotheses about a family datum.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

def projectionChartPolynomial (B : BaseCharts X) : B.exterior ⊕ Unit → (ℂ × ℂ) → ℂ
  | .inl _ => Prod.snd
  | .inr _ => fun z => z.1 * z.2

theorem totalProjection_in_chart (B : BaseCharts X) (i : B.exterior ⊕ Unit)
    (z : ℂ × ℂ) (hz : z ∈ (totalChart B i).target) :
    ((totalProjection B ((totalChart B i).symm z)) : ℂ) = projectionChartPolynomial B i z := by
  cases i with
  | inl x =>
    change (((totalBaseChart B (chartAt ℂ (x : X))).symm z).2 : ℂ) = z.2
    exact (nodeParameterDisk.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hz.2
  | inr u =>
    cases u
    change (((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm z).val).1 *
      (((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm z).val).2 = z.1 * z.2
    have h := (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hz
    change (((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm z).val) = z at h
    rw [h]

omit [ChartedSpace ℂ X] in
theorem projectionChartPolynomial_holomorphic (B : BaseCharts X) (i : B.exterior ⊕ Unit) :
    ContDiff ℂ ∞ (projectionChartPolynomial B i) := by
  cases i with
  | inl _ => exact contDiff_snd
  | inr _ => exact nodeProduct_holomorphic

theorem totalProjection_chart_holomorphic (B : BaseCharts X) (i : B.exterior ⊕ Unit) :
    ContDiffOn ℂ ∞ (fun z => ((totalProjection B ((totalChart B i).symm z)) : ℂ))
      (totalChart B i).target :=
  (projectionChartPolynomial_holomorphic B i).contDiffOn.congr
    (fun z hz => totalProjection_in_chart B i z hz)

/-- The actual global smoothing map is holomorphic for the constructed
two-dimensional complex atlas on the total quotient. -/
theorem totalProjection_holomorphic (B : BaseCharts X) [IsManifold complexModel ∞ X]
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := totalChartedSpace B
    ContMDiff nodeComplexModel complexModel ∞ (fun p => ((totalProjection B p) : ℂ)) := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  apply contMDiff_iff.mpr
  refine ⟨continuous_subtype_val.comp (totalProjection_continuous B), ?_⟩
  intro p y
  have h := totalProjection_chart_holomorphic B (total_chart_cover B p).choose
  simpa only [extChartAt, OpenPartialHomeomorph.extend, nodeComplexModel, complexModel,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.id_comp, Function.comp_def, PartialEquiv.refl_source, Set.preimage_univ,
    Set.inter_univ] using h

end ArithCoh.Jorgenson.Degeneration.Plumbing
