module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSupport
public import RequestProject.Archimedean.HeatKernelRescaledSpatialContinuity

/-! Fresh adapted reconstruction, requiring Lean validation.
A concrete common compact set for the actual residual's source and
target coordinates. It is the finite union of the real receiving-cutoff
supports and the original partition coordinate supports. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualSupportPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenResidualSupportIndexMeasurable : MeasurableSpace P.frames := ⊤

def complexFibreFrozenResidualPlaneSupport : Set ℂ :=
  ⋃ i : P.frames, tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i) ∪
    complexFibrePartitionChartCompact C σ hSmooth L P i

theorem complexFibreFrozenResidualPlaneSupport_isCompact :
    IsCompact (complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) :=
  isCompact_iUnion (fun i =>
    (complexFibrePartitionTargetCutoff C σ hSmooth L P i).hasCompactSupport.union
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i))

theorem complexFibreFrozenChartKernel_source_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ)
    {y : ℂ} (hy : y ∉ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) (x : ℂ) :
    complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y = 0 := by
  have hψ : y ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) :=
    fun h => hy (mem_iUnion.mpr ⟨j, Or.inl h⟩)
  have hz (z : ℂ) : complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j t z y = 0 := by
    simp only [complexFibreFrozenLocalPlaneKernel,
      chartSourceFrozenHeatKernel_source_zero _ _ _ t z hψ, Complex.ofReal_zero, ite_self]
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport, hz, mul_zero, ite_self]

theorem complexFibreFrozenResidualChartKernel_source_zero (i j : P.frames) (t : ℝ)
    {y : ℂ} (hy : y ∉ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) (x : ℂ) :
    complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y = 0 := by
  have hψ : y ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) :=
    fun h => hy (mem_iUnion.mpr ⟨j, Or.inl h⟩)
  have hz (z : ℂ) :
      complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j t z y = 0 := by
    apply chartCompactResidualKernel_source_zero
    exact fun h => hψ (postcompComplex_support _ h)
  simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport,
    hz, mul_zero, ite_self]

/-- Common-support version of the already proved overlap target support. -/
theorem complexFibreFrozenResidualChartKernel_target_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ)
    {x : ℂ} (hx : x ∉ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) (y : ℂ) :
    complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y = 0 := by
  apply complexFibreFrozenResidualChartKernel_target_zero
  exact fun h => hx (mem_iUnion.mpr ⟨i, Or.inr
    (complexFibreCutoffOverlapCompact_subset_partition C σ hSmooth L P i j h)⟩)

/-- The same genuine common receiving support also contains the frozen
heat array kernel's target support. -/
theorem complexFibreFrozenChartKernel_target_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ)
    {x : ℂ} (hx : x ∉ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) (y : ℂ) :
    complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y = 0 := by
  apply complexFibreFrozenChartKernel_target_zero
  exact fun h => hx (mem_iUnion.mpr ⟨i, Or.inr
    (complexFibreCutoffOverlapCompact_subset_partition C σ hSmooth L P i j h)⟩)

def complexFibreFrozenResidualCountedSupport : Set (P.frames × ℂ) :=
  univ ×ˢ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P

theorem complexFibreFrozenResidualCountedSupport_measurable :
    MeasurableSet (complexFibreFrozenResidualCountedSupport C σ hSmooth L P) :=
  MeasurableSet.univ.prod
    (complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P).isClosed.measurableSet

theorem complexFibreFrozenResidualCountedSupport_finite :
    finiteChartPlaneMeasure P.frames (complexFibreFrozenResidualCountedSupport C σ hSmooth L P) ≠ ⊤ := by
  rw [finiteChartPlaneMeasure, complexFibreFrozenResidualCountedSupport, Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top (Measure.count : Measure P.frames) univ)
    (complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P).measure_lt_top.ne

theorem complexFibreFrozenResidualCountedChartKernel_sourceSupport (T : ℝ) :
    HeatKernelSourceSupport (complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H) T
      (complexFibreFrozenResidualCountedSupport C σ hSmooth L P) := by
  intro t ht htT x y hy
  exact complexFibreFrozenResidualChartKernel_source_zero C σ hSmooth L P A H x.1 y.1 t
    (fun h => hy ⟨mem_univ _, h⟩) x.2

theorem complexFibreFrozenCountedChartKernel_sourceSupport (T : ℝ) :
    HeatKernelSourceSupport (complexFibreFrozenCountedChartKernel C σ hSmooth L P A) T
      (complexFibreFrozenResidualCountedSupport C σ hSmooth L P) := by
  intro t ht htT x y hy
  exact complexFibreFrozenChartKernel_source_zero_of_notMem_planeSupport C σ hSmooth L P A
    x.1 y.1 t (fun h => hy ⟨mem_univ _, h⟩) x.2

end ArithCoh.Archimedean
