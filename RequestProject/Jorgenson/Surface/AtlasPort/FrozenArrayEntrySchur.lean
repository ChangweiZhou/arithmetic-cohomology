module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenEntryEnvelope
public import RequestProject.Archimedean.HeatKernelEnvelopeSchur

/-! Literal finite-array entries packaged as genuine Schur kernels on the
working time interval. Their two mass constants are exposed exactly. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreFrozenChartEntryConstant (i j : P.frames) : ℝ :=
  (exists_complexFibreFrozenChartEntry_envelope 𝔛 P A H i j).choose

def complexFibreFrozenResidualChartEntryConstant (i j : P.frames) : ℝ :=
  (exists_complexFibreFrozenResidualChartEntry_envelope 𝔛 P A H i j).choose

theorem complexFibreFrozenChartEntryConstant_pos (i j : P.frames) :
    0 < complexFibreFrozenChartEntryConstant 𝔛 P A H i j :=
  (exists_complexFibreFrozenChartEntry_envelope 𝔛 P A H i j).choose_spec.1

theorem complexFibreFrozenResidualChartEntryConstant_pos (i j : P.frames) :
    0 < complexFibreFrozenResidualChartEntryConstant 𝔛 P A H i j :=
  (exists_complexFibreFrozenResidualChartEntry_envelope 𝔛 P A H i j).choose_spec.1

def complexFibreFrozenChartEntrySchurKernel (i j : P.frames) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatEnvelopeSchurKernel volume
    (exists_complexFibreFrozenChartEntry_envelope 𝔛 P A H i j).choose_spec.2 ht ht1

def complexFibreFrozenResidualChartEntrySchurKernel (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatEnvelopeSchurKernel volume
    (exists_complexFibreFrozenResidualChartEntry_envelope 𝔛 P A H i j).choose_spec.2 ht ht1

@[simp] theorem complexFibreFrozenChartEntrySchurKernel_kernel (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenChartEntrySchurKernel 𝔛 P A H i j t ht ht1).kernel =
      complexFibreFrozenChartKernel 𝔛 P A i j t := rfl

@[simp] theorem complexFibreFrozenResidualChartEntrySchurKernel_kernel (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenResidualChartEntrySchurKernel 𝔛 P A H i j t ht ht1).kernel =
      complexFibreFrozenResidualChartKernel 𝔛 P A H i j t := rfl

@[simp] theorem complexFibreFrozenChartEntrySchurKernel_rowConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenChartEntrySchurKernel 𝔛 P A H i j t ht ht1).rowConstant =
      complexFibreFrozenChartEntryConstant 𝔛 P A H i j := rfl

@[simp] theorem complexFibreFrozenChartEntrySchurKernel_columnConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenChartEntrySchurKernel 𝔛 P A H i j t ht ht1).columnConstant =
      complexFibreFrozenChartEntryConstant 𝔛 P A H i j := rfl

@[simp] theorem complexFibreFrozenResidualChartEntrySchurKernel_rowConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenResidualChartEntrySchurKernel 𝔛 P A H i j t ht ht1).rowConstant =
      complexFibreFrozenResidualChartEntryConstant 𝔛 P A H i j / Real.sqrt t := rfl

@[simp] theorem complexFibreFrozenResidualChartEntrySchurKernel_columnConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenResidualChartEntrySchurKernel 𝔛 P A H i j t ht ht1).columnConstant =
      complexFibreFrozenResidualChartEntryConstant 𝔛 P A H i j / Real.sqrt t := rfl

end ArithCoh.Archimedean.AtlasPort