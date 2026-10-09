module

public import RequestProject.Archimedean.ComplexFibreFiniteL2Coordinates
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

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteLocalizedGraphPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibreFiniteLocalizedGraphCoordinates
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      (P.frames → ChartL2) × (P.frames → ChartL2) :=
  (complexFibreFiniteL2Coordinates C σ hSmooth L P).prod
    (LinearMap.pi (fun i =>
      ((chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L i.val)).comp
        (chartDbar (complexFibreLineFrameTarget C σ hSmooth L i.val)).toLinearMap).comp
          (complexFibrePartitionCoefficientTestLinear C σ hSmooth L P i)))

def complexFibreFiniteLocalizedGraph
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    Submodule ℂ ((P.frames → ChartL2) × (P.frames → ChartL2)) :=
  (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates C σ hSmooth L P)).topologicalClosure

theorem complexFibreFiniteLocalizedGraph_component_mem
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    {q : (P.frames → ChartL2) × (P.frames → ChartL2)}
    (hq : q ∈ complexFibreFiniteLocalizedGraph C σ hSmooth L P) (i : P.frames) :
    (q.1 i, q.2 i) ∈ chartDbarClosedGraph := by
  have hc : IsClosed {p : (P.frames → ChartL2) × (P.frames → ChartL2) |
      (p.1 i, p.2 i) ∈ chartDbarClosedGraph} :=
    (LinearMap.range chartDbarTestGraph).isClosed_topologicalClosure.preimage (by fun_prop)
  apply (closure_minimal ?_ hc) hq
  rintro _ ⟨f, rfl⟩
  exact chartCoefficientTest_closedGraph_mem (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)

theorem complexFibreFiniteLocalizedGraph_support
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    {q : (P.frames → ChartL2) × (P.frames → ChartL2)}
    (hq : q ∈ complexFibreFiniteLocalizedGraph C σ hSmooth L P) (i : P.frames) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i → q.1 i z = 0 := by
  have hc : IsClosed {p : (P.frames → ChartL2) × (P.frames → ChartL2) |
      ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i → p.1 i z = 0} := by
    have hclosed := isClosed_chartL2_supported _
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).isClosed.measurableSet
    exact hclosed.preimage (by fun_prop)
  apply (closure_minimal ?_ hc) hq
  rintro _ ⟨f, rfl⟩
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)]
    with z hz ht
  change chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) z = 0
  rw [hz]
  exact image_eq_zero_of_notMem_tsupport (fun hs => ht
    (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P i f hs))

theorem complexFibreFiniteLocalizedGraph_zero
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) {v : P.frames → ChartL2}
    (hv : ((0 : P.frames → ChartL2), v) ∈ complexFibreFiniteLocalizedGraph C σ hSmooth L P) :
    v = 0 := by
  funext i
  exact chartDbarClosedGraph_zero (complexFibreFiniteLocalizedGraph_component_mem C σ hSmooth L P hv i)

instance (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    CompleteSpace (complexFibreFiniteLocalizedGraph C σ hSmooth L P) := by
  unfold complexFibreFiniteLocalizedGraph
  infer_instance

def complexFibreFiniteLocalizedGraphInput
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreFiniteLocalizedGraph C σ hSmooth L P →L[ℂ] (P.frames → ChartL2) :=
  (ContinuousLinearMap.fst ℂ _ _).comp (complexFibreFiniteLocalizedGraph C σ hSmooth L P).subtypeL

def complexFibreFiniteLocalizedGraphDerivative
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreFiniteLocalizedGraph C σ hSmooth L P →L[ℂ] (P.frames → ChartL2) :=
  (ContinuousLinearMap.snd ℂ _ _).comp (complexFibreFiniteLocalizedGraph C σ hSmooth L P).subtypeL

theorem complexFibreFiniteLocalizedGraphInput_injective
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    Function.Injective (complexFibreFiniteLocalizedGraphInput C σ hSmooth L P) := by
  intro p q hpq
  change p.val.1 = q.val.1 at hpq
  apply Subtype.ext
  apply Prod.ext hpq
  have hd := (complexFibreFiniteLocalizedGraph C σ hSmooth L P).sub_mem p.property q.property
  change (p.val.1 - q.val.1, p.val.2 - q.val.2) ∈ complexFibreFiniteLocalizedGraph C σ hSmooth L P at hd
  rw [sub_eq_zero.mpr hpq] at hd
  exact sub_eq_zero.mp (complexFibreFiniteLocalizedGraph_zero C σ hSmooth L P hd)

def complexFibreFiniteLocalizedGraphComponent
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (g : complexFibreFiniteLocalizedGraph C σ hSmooth L P) (i : P.frames) : chartDbarClosedGraph :=
  ⟨(g.val.1 i, g.val.2 i), complexFibreFiniteLocalizedGraph_component_mem C σ hSmooth L P g.property i⟩

theorem complexFibreFiniteLocalizedGraph_rellich
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (S : Set (complexFibreFiniteLocalizedGraph C σ hSmooth L P)) {M B : ℝ}
    (hnorm : ∀ g ∈ S, ‖complexFibreFiniteLocalizedGraphInput C σ hSmooth L P g‖ ≤ M)
    (hderiv : ∀ g ∈ S, ‖complexFibreFiniteLocalizedGraphDerivative C σ hSmooth L P g‖ ≤ B) :
    IsCompact (closure (complexFibreFiniteLocalizedGraphInput C σ hSmooth L P '' S)) := by
  let A := fun i : P.frames => closure (chartDbarGraphInput ''
    ((fun g => complexFibreFiniteLocalizedGraphComponent C σ hSmooth L P g i) '' S))
  have hA : ∀ i, IsCompact (A i) := by
    intro i
    have hb := (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).isBounded
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    apply isCompact_closure_closedGraph_input _ (R := R) (M := M) (B := B)
    · rintro _ ⟨g, hg, rfl⟩
      exact (norm_le_pi_norm (complexFibreFiniteLocalizedGraphInput C σ hSmooth L P g) i).trans
        (hnorm g hg)
    · rintro _ ⟨g, hg, rfl⟩
      exact (norm_le_pi_norm (complexFibreFiniteLocalizedGraphDerivative C σ hSmooth L P g) i).trans
        (hderiv g hg)
    · rintro _ ⟨g, hg, rfl⟩
      filter_upwards [complexFibreFiniteLocalizedGraph_support C σ hSmooth L P g.property i]
        with z hz ht
      exact hz (fun hs => ht (hR hs))
  have hprod := isCompact_pi_infinite hA
  apply hprod.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hprod.isClosed
  rintro _ ⟨g, hg, rfl⟩ i
  exact subset_closure ⟨complexFibreFiniteLocalizedGraphComponent C σ hSmooth L P g i,
    ⟨g, hg, rfl⟩, rfl⟩

/-- Compact input projection from the completed actual localized coefficient
graph, obtained from local energy estimates and constructed compact supports. -/
theorem complexFibreFiniteLocalizedGraphInput_isCompactOperator
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    IsCompactOperator (complexFibreFiniteLocalizedGraphInput C σ hSmooth L P) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (complexFibreFiniteLocalizedGraphInput C σ hSmooth L P).toLinearMap zero_lt_one).mpr
  apply complexFibreFiniteLocalizedGraph_rellich C σ hSmooth L P _ (M := 1) (B := 1)
  · intro g hg
    exact (norm_fst_le g.val).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hg)
  · intro g hg
    exact (norm_snd_le g.val).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hg)

end ArithCoh.Archimedean
