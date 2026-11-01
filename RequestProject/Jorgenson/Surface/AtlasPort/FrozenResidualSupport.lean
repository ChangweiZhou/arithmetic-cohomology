module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSupport
public import RequestProject.Archimedean.HeatKernelRescaledSpatialContinuity

/-! Fresh adapted reconstruction, requiring Lean validation.
A concrete common compact set for the actual residual's source and
target coordinates. It is the finite union of the real receiving-cutoff
supports and the original partition coordinate supports. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance frozenResidualSupportIndexMeasurable : MeasurableSpace P.frames := ⊤

def complexFibreFrozenResidualPlaneSupport : Set ℂ :=
  ⋃ i : P.frames, tsupport (complexFibrePartitionTargetCutoff 𝔛 P i) ∪
    complexFibrePartitionChartCompact 𝔛 P i

theorem complexFibreFrozenResidualPlaneSupport_isCompact :
    IsCompact (complexFibreFrozenResidualPlaneSupport 𝔛 P) :=
  isCompact_iUnion (fun i =>
    (complexFibrePartitionTargetCutoff 𝔛 P i).hasCompactSupport.union
      (complexFibrePartitionChartCompact_isCompact 𝔛 P i))

theorem complexFibreFrozenChartKernel_source_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ)
    {y : ℂ} (hy : y ∉ complexFibreFrozenResidualPlaneSupport 𝔛 P) (x : ℂ) :
    complexFibreFrozenChartKernel 𝔛 P A i j t x y = 0 := by
  have hψ : y ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) :=
    fun h => hy (mem_iUnion.mpr ⟨j, Or.inl h⟩)
  have hz (z : ℂ) : complexFibreFrozenLocalPlaneKernel 𝔛 P A j t z y = 0 := by
    simp only [complexFibreFrozenLocalPlaneKernel,
      chartSourceFrozenHeatKernel_source_zero _ _ _ t z hψ, Complex.ofReal_zero, ite_self]
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport, hz, mul_zero, ite_self]

theorem complexFibreFrozenResidualChartKernel_source_zero (i j : P.frames) (t : ℝ)
    {y : ℂ} (hy : y ∉ complexFibreFrozenResidualPlaneSupport 𝔛 P) (x : ℂ) :
    complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y = 0 := by
  have hψ : y ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) :=
    fun h => hy (mem_iUnion.mpr ⟨j, Or.inl h⟩)
  have hz (z : ℂ) :
      complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j t z y = 0 := by
    apply chartCompactResidualKernel_source_zero
    exact fun h => hψ (postcompComplex_support _ h)
  simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport,
    hz, mul_zero, ite_self]

/-- Common-support version of the already proved overlap target support. -/
theorem complexFibreFrozenResidualChartKernel_target_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ)
    {x : ℂ} (hx : x ∉ complexFibreFrozenResidualPlaneSupport 𝔛 P) (y : ℂ) :
    complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y = 0 := by
  apply complexFibreFrozenResidualChartKernel_target_zero
  exact fun h => hx (mem_iUnion.mpr ⟨i, Or.inr
    (complexFibreCutoffOverlapCompact_subset_partition 𝔛 P i j h)⟩)

/-- The same genuine common receiving support also contains the frozen
heat array kernel's target support. -/
theorem complexFibreFrozenChartKernel_target_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ)
    {x : ℂ} (hx : x ∉ complexFibreFrozenResidualPlaneSupport 𝔛 P) (y : ℂ) :
    complexFibreFrozenChartKernel 𝔛 P A i j t x y = 0 := by
  apply complexFibreFrozenChartKernel_target_zero
  exact fun h => hx (mem_iUnion.mpr ⟨i, Or.inr
    (complexFibreCutoffOverlapCompact_subset_partition 𝔛 P i j h)⟩)

def complexFibreFrozenResidualCountedSupport : Set (P.frames × ℂ) :=
  univ ×ˢ complexFibreFrozenResidualPlaneSupport 𝔛 P

theorem complexFibreFrozenResidualCountedSupport_measurable :
    MeasurableSet (complexFibreFrozenResidualCountedSupport 𝔛 P) :=
  MeasurableSet.univ.prod
    (complexFibreFrozenResidualPlaneSupport_isCompact 𝔛 P).isClosed.measurableSet

theorem complexFibreFrozenResidualCountedSupport_finite :
    finiteChartPlaneMeasure P.frames (complexFibreFrozenResidualCountedSupport 𝔛 P) ≠ ⊤ := by
  rw [finiteChartPlaneMeasure, complexFibreFrozenResidualCountedSupport, Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top (Measure.count : Measure P.frames) univ)
    (complexFibreFrozenResidualPlaneSupport_isCompact 𝔛 P).measure_lt_top.ne

theorem complexFibreFrozenResidualCountedChartKernel_sourceSupport (T : ℝ) :
    HeatKernelSourceSupport (complexFibreFrozenResidualCountedChartKernel 𝔛 P A H) T
      (complexFibreFrozenResidualCountedSupport 𝔛 P) := by
  intro t ht htT x y hy
  exact complexFibreFrozenResidualChartKernel_source_zero 𝔛 P A H x.1 y.1 t
    (fun h => hy ⟨mem_univ _, h⟩) x.2

theorem complexFibreFrozenCountedChartKernel_sourceSupport (T : ℝ) :
    HeatKernelSourceSupport (complexFibreFrozenCountedChartKernel 𝔛 P A) T
      (complexFibreFrozenResidualCountedSupport 𝔛 P) := by
  intro t ht htT x y hy
  exact complexFibreFrozenChartKernel_source_zero_of_notMem_planeSupport 𝔛 P A
    x.1 y.1 t (fun h => hy ⟨mem_univ _, h⟩) x.2

end ArithCoh.Archimedean.AtlasPort