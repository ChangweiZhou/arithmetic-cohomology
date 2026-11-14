module

public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteL2Coordinates
public import RequestProject.Archimedean.ChartL2Support
public import RequestProject.Archimedean.ChartClosedGraphRellich
public import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Complete graph of actual finitely localized smooth line coefficients

The graph is the closure of the original section's finite L2 coordinates and
their literal chart derivatives. Its input projection is injective and compact.
This is a localized coefficient graph: identifying its derivative coordinate
with the original global Dolbeault differential still requires the supported
Leibniz comparison and overlap estimates.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory Set

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibreFiniteLocalizedGraphCoordinates
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ →ₗ[ℂ]
      (P.frames → ChartL2) × (P.frames → ChartL2) :=
  (complexFibreFiniteL2Coordinates 𝔛 P).prod
    (LinearMap.pi (fun i =>
      ((chartTestL2Linear (complexFibreLineFrameTarget 𝔛 i.val)).comp
        (chartDbar (complexFibreLineFrameTarget 𝔛 i.val)).toLinearMap).comp
          (complexFibrePartitionCoefficientTestLinear 𝔛 P i)))

def complexFibreFiniteLocalizedGraph
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    Submodule ℂ ((P.frames → ChartL2) × (P.frames → ChartL2)) :=
  (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates 𝔛 P)).topologicalClosure

theorem complexFibreFiniteLocalizedGraph_component_mem
    (P : ComplexFibreFiniteFramePartition 𝔛)
    {q : (P.frames → ChartL2) × (P.frames → ChartL2)}
    (hq : q ∈ complexFibreFiniteLocalizedGraph 𝔛 P) (i : P.frames) :
    (q.1 i, q.2 i) ∈ chartDbarClosedGraph := by
  have hc : IsClosed {p : (P.frames → ChartL2) × (P.frames → ChartL2) |
      (p.1 i, p.2 i) ∈ chartDbarClosedGraph} :=
    (LinearMap.range chartDbarTestGraph).isClosed_topologicalClosure.preimage (by fun_prop)
  apply (closure_minimal ?_ hc) hq
  rintro _ ⟨f, rfl⟩
  exact chartCoefficientTest_closedGraph_mem (complexFibrePartitionCoefficientTest 𝔛 P i f)

theorem complexFibreFiniteLocalizedGraph_support
    (P : ComplexFibreFiniteFramePartition 𝔛)
    {q : (P.frames → ChartL2) × (P.frames → ChartL2)}
    (hq : q ∈ complexFibreFiniteLocalizedGraph 𝔛 P) (i : P.frames) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i → q.1 i z = 0 := by
  have hc : IsClosed {p : (P.frames → ChartL2) × (P.frames → ChartL2) |
      ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i → p.1 i z = 0} := by
    have hclosed := isClosed_chartL2_supported _
      (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isClosed.measurableSet
    exact hclosed.preimage (by fun_prop)
  apply (closure_minimal ?_ hc) hq
  rintro _ ⟨f, rfl⟩
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P i f)]
    with z hz ht
  change chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P i f) z = 0
  rw [hz]
  exact image_eq_zero_of_notMem_tsupport (fun hs => ht
    (complexFibrePartitionCoefficientTest_tsupport 𝔛 P i f hs))

theorem complexFibreFiniteLocalizedGraph_zero
    (P : ComplexFibreFiniteFramePartition 𝔛) {v : P.frames → ChartL2}
    (hv : ((0 : P.frames → ChartL2), v) ∈ complexFibreFiniteLocalizedGraph 𝔛 P) :
    v = 0 := by
  funext i
  exact chartDbarClosedGraph_zero (complexFibreFiniteLocalizedGraph_component_mem 𝔛 P hv i)

instance (P : ComplexFibreFiniteFramePartition 𝔛) :
    CompleteSpace (complexFibreFiniteLocalizedGraph 𝔛 P) := by
  unfold complexFibreFiniteLocalizedGraph
  infer_instance

def complexFibreFiniteLocalizedGraphInput
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreFiniteLocalizedGraph 𝔛 P →L[ℂ] (P.frames → ChartL2) :=
  (ContinuousLinearMap.fst ℂ _ _).comp (complexFibreFiniteLocalizedGraph 𝔛 P).subtypeL

def complexFibreFiniteLocalizedGraphDerivative
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreFiniteLocalizedGraph 𝔛 P →L[ℂ] (P.frames → ChartL2) :=
  (ContinuousLinearMap.snd ℂ _ _).comp (complexFibreFiniteLocalizedGraph 𝔛 P).subtypeL

theorem complexFibreFiniteLocalizedGraphInput_injective
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    Function.Injective (complexFibreFiniteLocalizedGraphInput 𝔛 P) := by
  intro p q hpq
  change p.val.1 = q.val.1 at hpq
  apply Subtype.ext
  apply Prod.ext hpq
  have hd := (complexFibreFiniteLocalizedGraph 𝔛 P).sub_mem p.property q.property
  change (p.val.1 - q.val.1, p.val.2 - q.val.2) ∈ complexFibreFiniteLocalizedGraph 𝔛 P at hd
  rw [sub_eq_zero.mpr hpq] at hd
  exact sub_eq_zero.mp (complexFibreFiniteLocalizedGraph_zero 𝔛 P hd)

def complexFibreFiniteLocalizedGraphComponent
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (g : complexFibreFiniteLocalizedGraph 𝔛 P) (i : P.frames) : chartDbarClosedGraph :=
  ⟨(g.val.1 i, g.val.2 i), complexFibreFiniteLocalizedGraph_component_mem 𝔛 P g.property i⟩

theorem complexFibreFiniteLocalizedGraph_rellich
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (S : Set (complexFibreFiniteLocalizedGraph 𝔛 P)) {M B : ℝ}
    (hnorm : ∀ g ∈ S, ‖complexFibreFiniteLocalizedGraphInput 𝔛 P g‖ ≤ M)
    (hderiv : ∀ g ∈ S, ‖complexFibreFiniteLocalizedGraphDerivative 𝔛 P g‖ ≤ B) :
    IsCompact (closure (complexFibreFiniteLocalizedGraphInput 𝔛 P '' S)) := by
  let A := fun i : P.frames => closure (chartDbarGraphInput ''
    ((fun g => complexFibreFiniteLocalizedGraphComponent 𝔛 P g i) '' S))
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    have hb := (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isBounded
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    apply isCompact_closure_closedGraph_input _ (R := R) (M := M) (B := B)
    · rintro _ ⟨g, hg, rfl⟩
      exact (norm_le_pi_norm (complexFibreFiniteLocalizedGraphInput 𝔛 P g) i).trans
        (hnorm g hg)
    · rintro _ ⟨g, hg, rfl⟩
      exact (norm_le_pi_norm (complexFibreFiniteLocalizedGraphDerivative 𝔛 P g) i).trans
        (hderiv g hg)
    · rintro _ ⟨g, hg, rfl⟩
      filter_upwards [complexFibreFiniteLocalizedGraph_support 𝔛 P g.property i]
        with z hz ht
      exact hz (fun hs => ht (hR hs))
  have hprod := isCompact_pi_infinite hA
  apply hprod.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hprod.isClosed
  rintro _ ⟨g, hg, rfl⟩ i
  exact subset_closure ⟨complexFibreFiniteLocalizedGraphComponent 𝔛 P g i,
    ⟨g, hg, rfl⟩, rfl⟩

/-- Compact input projection from the completed actual localized coefficient
graph, obtained from local energy estimates and constructed compact supports. -/
theorem complexFibreFiniteLocalizedGraphInput_isCompactOperator
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    IsCompactOperator (complexFibreFiniteLocalizedGraphInput 𝔛 P) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (complexFibreFiniteLocalizedGraphInput 𝔛 P).toLinearMap zero_lt_one).mpr
  apply complexFibreFiniteLocalizedGraph_rellich 𝔛 P _ (M := 1) (B := 1)
  · intro g hg
    exact (norm_fst_le g.val).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hg)
  · intro g hg
    exact (norm_snd_le g.val).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hg)

end ArithCoh.Archimedean.AtlasPort