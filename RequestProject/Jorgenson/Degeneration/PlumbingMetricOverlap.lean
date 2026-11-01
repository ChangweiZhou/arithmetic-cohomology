module

public import RequestProject.Jorgenson.Degeneration.PlumbingBackgroundMetric
public import RequestProject.Jorgenson.Degeneration.GluingCoordinateRelation

/-! # The actual overlap for the graft metric's smaller open cover -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

def metricExteriorPartial (B : BaseCharts X) : OpenPartialHomeomorph B.metricExterior B.exterior := by
  letI := B.metricExterior_nonempty
  exact (metricExteriorToExterior_openEmbedding B).toOpenPartialHomeomorph (metricExteriorToExterior B)

omit [ChartedSpace ℂ X] in
theorem metricExteriorPartial_source (B : BaseCharts X) : (metricExteriorPartial B).source = univ := rfl

omit [ChartedSpace ℂ X] in
theorem metricExteriorPartial_apply (B : BaseCharts X) (x : B.metricExterior) :
    metricExteriorPartial B x = metricExteriorToExterior B x := rfl

def metricOverlap (B : BaseCharts X) (τ : Parameter) : OpenPartialHomeomorph B.metricExterior τ.neck :=
  (metricExteriorPartial B).trans (overlap B τ)

theorem metricOverlap_source (B : BaseCharts X) (τ : Parameter) (x : B.metricExterior) :
    x ∈ (metricOverlap B τ).source ↔ metricExteriorToExterior B x ∈ (overlap B τ).source := by
  rw [metricOverlap, OpenPartialHomeomorph.trans_source, metricExteriorPartial_source]
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, metricExteriorPartial_apply]

omit [ChartedSpace ℂ X] in
theorem metricOverlap_apply (B : BaseCharts X) (τ : Parameter) (x : B.metricExterior) :
    metricOverlap B τ x = overlap B τ (metricExteriorToExterior B x) := rfl

theorem metric_overlap_relation (B : BaseCharts X) (τ : Parameter) (x : B.metricExterior) (y : τ.neck) :
    metricExteriorInclusion B τ x = neckInclusion B τ y ↔
      x ∈ (metricOverlap B τ).source ∧ metricOverlap B τ x = y := by
  change OpenGluing.left (overlap B τ) (metricExteriorToExterior B x) = OpenGluing.right (overlap B τ) y ↔ _
  rw [OpenGluing.left_eq_right, metricOverlap_source, metricOverlap_apply]

theorem metric_cross_transition (B : BaseCharts X) (τ : Parameter) (i : BaseMetricIndex X) :
    transition (metricChart B τ) (Sum.inl i) (Sum.inr ()) ≈
      (restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i).symm.trans
        ((metricOverlap B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) :=
  OpenGluing.cross_lift_transition_of_relation (metricOverlap B τ)
    (metricExterior_openEmbedding B τ) (neck_openEmbedding B τ) (metric_overlap_relation B τ)
    (restrictionChart baseMetricChart B.metricExterior B.metricExterior_nonempty i)
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)

theorem metricOverlap_cases (B : BaseCharts X) (τ : Parameter) (x : B.metricExterior)
    (hx : x ∈ (metricOverlap B τ).source) :
    metricExteriorToExterior B x ∈ (firstBranch B τ).source ∨
      metricExteriorToExterior B x ∈ (secondBranch B τ).source := by
  have h := (metricOverlap_source B τ x).mp hx
  rwa [overlap_source] at h

theorem metricOverlap_first_apply (B : BaseCharts X) (τ : Parameter) (x : B.metricExterior)
    (hx : metricExteriorToExterior B x ∈ (firstBranch B τ).source) :
    ((metricOverlap B τ x : τ.neck) : ℂ) = B.first x := by
  rw [metricOverlap_apply, overlap_first B τ _ hx, firstBranch_apply B τ _ hx]
  rfl

theorem metricOverlap_second_apply (B : BaseCharts X) (τ : Parameter) (x : B.metricExterior)
    (hx : metricExteriorToExterior B x ∈ (secondBranch B τ).source) :
    ((metricOverlap B τ x : τ.neck) : ℂ) = τ.value / B.second x := by
  rw [metricOverlap_apply, overlap_second B τ _ hx, secondBranch_apply B τ _ hx]
  rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
