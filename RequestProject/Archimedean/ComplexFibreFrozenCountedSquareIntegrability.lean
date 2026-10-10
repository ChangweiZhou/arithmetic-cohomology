module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelFiniteTargetSquareIntegrability

/-! Joint L2 integrability of the literal counted frozen and residual
kernels. Finite target measure comes from the actual compact chart overlaps;
the mass and sup estimates come from the constructed geometric envelopes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenCountedSquarePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤

def complexFibreFrozenCountedTargetSupport : Set (P.frames × ℂ) :=
  Set.univ ×ˢ (⋃ i : P.frames, ⋃ j : P.frames,
    complexFibreCutoffOverlapCompact C σ hSmooth L P i j)

theorem complexFibreFrozenCountedTargetSupport_measurable :
    MeasurableSet (complexFibreFrozenCountedTargetSupport C σ hSmooth L P) := by
  apply MeasurableSet.prod MeasurableSet.univ
  apply IsClosed.measurableSet
  exact (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j).isClosed

theorem complexFibreFrozenCountedTargetSupport_measure_ne_top :
    finiteChartPlaneMeasure P.frames
      (complexFibreFrozenCountedTargetSupport C σ hSmooth L P) ≠ ⊤ := by
  have hc : IsCompact (⋃ i : P.frames, ⋃ j : P.frames,
      complexFibreCutoffOverlapCompact C σ hSmooth L P i j) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j =>
      complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j
  rw [complexFibreFrozenCountedTargetSupport, finiteChartPlaneMeasure, Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) hc.measure_ne_top

theorem complexFibreFrozenCountedChartKernel_target_zero
    (t : ℝ) {x : P.frames × ℂ}
    (hx : x ∉ complexFibreFrozenCountedTargetSupport C σ hSmooth L P)
    (y : P.frames × ℂ) :
    complexFibreFrozenCountedChartKernel C σ hSmooth L P A t x y = 0 := by
  apply complexFibreFrozenChartKernel_target_zero C σ hSmooth L P A x.1 y.1 t
  intro hxy
  apply hx
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, Set.mem_iUnion.2 ⟨y.1,hxy⟩⟩⟩

theorem complexFibreFrozenResidualCountedChartKernel_target_zero
    (t : ℝ) {x : P.frames × ℂ}
    (hx : x ∉ complexFibreFrozenCountedTargetSupport C σ hSmooth L P)
    (y : P.frames × ℂ) :
    complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H t x y = 0 := by
  apply complexFibreFrozenResidualChartKernel_target_zero C σ hSmooth L P A H x.1 y.1 t
  intro hxy
  apply hx
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, Set.mem_iUnion.2 ⟨y.1,hxy⟩⟩⟩

include H in
theorem exists_complexFibreFrozenCountedChartKernel_square_bound :
    ∃ B > 0, ∀ t, 0 < t → t ≤ 1 →
      MemLp (Function.uncurry (complexFibreFrozenCountedChartKernel C σ hSmooth L P A t)) 2
          ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ),
        ‖complexFibreFrozenCountedChartKernel C σ hSmooth L P A t z.1 z.2‖^2
          ∂(finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ≤
        B^2/t*(finiteChartPlaneMeasure P.frames).real
          (complexFibreFrozenCountedTargetSupport C σ hSmooth L P) := by
  obtain ⟨B,hB,hQ⟩ := exists_complexFibreFrozenCountedChartKernel_envelope C σ hSmooth L P A H
  refine ⟨B,hB,fun t ht ht1 => ?_⟩
  exact measureHeatKernel_memLp_two_of_finite_target_support
    (finiteChartPlaneMeasure P.frames) hQ ht ht1
    (complexFibreFrozenCountedTargetSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top C σ hSmooth L P)
    (fun x hx y => complexFibreFrozenCountedChartKernel_target_zero C σ hSmooth L P A t hx y)

theorem exists_complexFibreFrozenResidualCountedChartKernel_square_bound :
    ∃ B > 0, ∀ t, 0 < t → t ≤ 1 →
      MemLp (Function.uncurry (complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H t)) 2
          ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ),
        ‖complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H t z.1 z.2‖^2
          ∂(finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ≤
        (B / Real.sqrt t)^2/t*(finiteChartPlaneMeasure P.frames).real
          (complexFibreFrozenCountedTargetSupport C σ hSmooth L P) := by
  obtain ⟨B,hB,hE⟩ := exists_complexFibreFrozenResidualCountedChartKernel_envelope C σ hSmooth L P A H
  refine ⟨B,hB,fun t ht ht1 => ?_⟩
  exact measureHeatKernel_memLp_two_of_finite_target_support
    (finiteChartPlaneMeasure P.frames) hE ht ht1
    (complexFibreFrozenCountedTargetSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top C σ hSmooth L P)
    (fun x hx y => complexFibreFrozenResidualCountedChartKernel_target_zero C σ hSmooth L P A H t hx y)

include H in
theorem complexFibreFrozenCountedChartKernel_memLp_two (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    MemLp (Function.uncurry (complexFibreFrozenCountedChartKernel C σ hSmooth L P A t)) 2
      ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) := by
  obtain ⟨B,hB,hQ⟩ := exists_complexFibreFrozenCountedChartKernel_square_bound C σ hSmooth L P A H
  exact (hQ t ht ht1).1

theorem complexFibreFrozenResidualCountedChartKernel_memLp_two (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    MemLp (Function.uncurry (complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H t)) 2
      ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) := by
  obtain ⟨B,hB,hE⟩ := exists_complexFibreFrozenResidualCountedChartKernel_square_bound C σ hSmooth L P A H
  exact (hE t ht ht1).1

end ArithCoh.Archimedean
