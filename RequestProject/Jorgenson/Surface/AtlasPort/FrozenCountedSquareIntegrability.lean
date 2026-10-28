module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelFiniteTargetSquareIntegrability

/-! Joint L2 integrability of the literal counted frozen and residual
kernels. Finite target measure comes from the actual compact chart overlaps;
the mass and sup estimates come from the constructed geometric envelopes. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance frozenCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤

def complexFibreFrozenCountedTargetSupport : Set (P.frames × ℂ) :=
  Set.univ ×ˢ (⋃ i : P.frames, ⋃ j : P.frames,
    complexFibreCutoffOverlapCompact 𝔛 P i j)

theorem complexFibreFrozenCountedTargetSupport_measurable :
    MeasurableSet (complexFibreFrozenCountedTargetSupport 𝔛 P) := by
  apply MeasurableSet.prod MeasurableSet.univ
  apply IsClosed.measurableSet
  exact (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j).isClosed

theorem complexFibreFrozenCountedTargetSupport_measure_ne_top :
    finiteChartPlaneMeasure P.frames
      (complexFibreFrozenCountedTargetSupport 𝔛 P) ≠ ⊤ := by
  have hc : IsCompact (⋃ i : P.frames, ⋃ j : P.frames,
      complexFibreCutoffOverlapCompact 𝔛 P i j) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j =>
      complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j
  rw [complexFibreFrozenCountedTargetSupport, finiteChartPlaneMeasure, Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) hc.measure_ne_top

theorem complexFibreFrozenCountedChartKernel_target_zero
    (t : ℝ) {x : P.frames × ℂ}
    (hx : x ∉ complexFibreFrozenCountedTargetSupport 𝔛 P)
    (y : P.frames × ℂ) :
    complexFibreFrozenCountedChartKernel 𝔛 P A t x y = 0 := by
  apply complexFibreFrozenChartKernel_target_zero 𝔛 P A x.1 y.1 t
  intro hxy
  apply hx
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, Set.mem_iUnion.2 ⟨y.1,hxy⟩⟩⟩

theorem complexFibreFrozenResidualCountedChartKernel_target_zero
    (t : ℝ) {x : P.frames × ℂ}
    (hx : x ∉ complexFibreFrozenCountedTargetSupport 𝔛 P)
    (y : P.frames × ℂ) :
    complexFibreFrozenResidualCountedChartKernel 𝔛 P A H t x y = 0 := by
  apply complexFibreFrozenResidualChartKernel_target_zero 𝔛 P A H x.1 y.1 t
  intro hxy
  apply hx
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨x.1, Set.mem_iUnion.2 ⟨y.1,hxy⟩⟩⟩

include H in
theorem exists_complexFibreFrozenCountedChartKernel_square_bound :
    ∃ B > 0, ∀ t, 0 < t → t ≤ 1 →
      MemLp (Function.uncurry (complexFibreFrozenCountedChartKernel 𝔛 P A t)) 2
          ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ),
        ‖complexFibreFrozenCountedChartKernel 𝔛 P A t z.1 z.2‖^2
          ∂(finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ≤
        B^2/t*(finiteChartPlaneMeasure P.frames).real
          (complexFibreFrozenCountedTargetSupport 𝔛 P) := by
  obtain ⟨B,hB,hQ⟩ := exists_complexFibreFrozenCountedChartKernel_envelope 𝔛 P A H
  refine ⟨B,hB,fun t ht ht1 => ?_⟩
  exact measureHeatKernel_memLp_two_of_finite_target_support
    (finiteChartPlaneMeasure P.frames) hQ ht ht1
    (complexFibreFrozenCountedTargetSupport_measurable 𝔛 P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top 𝔛 P)
    (fun x hx y => complexFibreFrozenCountedChartKernel_target_zero 𝔛 P A t hx y)

theorem exists_complexFibreFrozenResidualCountedChartKernel_square_bound :
    ∃ B > 0, ∀ t, 0 < t → t ≤ 1 →
      MemLp (Function.uncurry (complexFibreFrozenResidualCountedChartKernel 𝔛 P A H t)) 2
          ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ),
        ‖complexFibreFrozenResidualCountedChartKernel 𝔛 P A H t z.1 z.2‖^2
          ∂(finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) ≤
        (B / Real.sqrt t)^2/t*(finiteChartPlaneMeasure P.frames).real
          (complexFibreFrozenCountedTargetSupport 𝔛 P) := by
  obtain ⟨B,hB,hE⟩ := exists_complexFibreFrozenResidualCountedChartKernel_envelope 𝔛 P A H
  refine ⟨B,hB,fun t ht ht1 => ?_⟩
  exact measureHeatKernel_memLp_two_of_finite_target_support
    (finiteChartPlaneMeasure P.frames) hE ht ht1
    (complexFibreFrozenCountedTargetSupport_measurable 𝔛 P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top 𝔛 P)
    (fun x hx y => complexFibreFrozenResidualCountedChartKernel_target_zero 𝔛 P A H t hx y)

include H in
theorem complexFibreFrozenCountedChartKernel_memLp_two (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    MemLp (Function.uncurry (complexFibreFrozenCountedChartKernel 𝔛 P A t)) 2
      ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) := by
  obtain ⟨B,hB,hQ⟩ := exists_complexFibreFrozenCountedChartKernel_square_bound 𝔛 P A H
  exact (hQ t ht ht1).1

theorem complexFibreFrozenResidualCountedChartKernel_memLp_two (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    MemLp (Function.uncurry (complexFibreFrozenResidualCountedChartKernel 𝔛 P A H t)) 2
      ((finiteChartPlaneMeasure P.frames).prod (finiteChartPlaneMeasure P.frames)) := by
  obtain ⟨B,hB,hE⟩ := exists_complexFibreFrozenResidualCountedChartKernel_square_bound 𝔛 P A H
  exact (hE t ht ht1).1

end ArithCoh.Archimedean.AtlasPort