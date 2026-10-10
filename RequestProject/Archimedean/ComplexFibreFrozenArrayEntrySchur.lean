module

public import RequestProject.Archimedean.ComplexFibreFrozenEntryEnvelope
public import RequestProject.Archimedean.HeatKernelEnvelopeSchur

/-! Literal finite-array entries packaged as genuine Schur kernels on the
working time interval. Their two mass constants are exposed exactly. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenArrayEntrySchurPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreFrozenChartEntryConstant (i j : P.frames) : ℝ :=
  (exists_complexFibreFrozenChartEntry_envelope C σ hSmooth L P A H i j).choose

def complexFibreFrozenResidualChartEntryConstant (i j : P.frames) : ℝ :=
  (exists_complexFibreFrozenResidualChartEntry_envelope C σ hSmooth L P A H i j).choose

theorem complexFibreFrozenChartEntryConstant_pos (i j : P.frames) :
    0 < complexFibreFrozenChartEntryConstant C σ hSmooth L P A H i j :=
  (exists_complexFibreFrozenChartEntry_envelope C σ hSmooth L P A H i j).choose_spec.1

theorem complexFibreFrozenResidualChartEntryConstant_pos (i j : P.frames) :
    0 < complexFibreFrozenResidualChartEntryConstant C σ hSmooth L P A H i j :=
  (exists_complexFibreFrozenResidualChartEntry_envelope C σ hSmooth L P A H i j).choose_spec.1

def complexFibreFrozenChartEntrySchurKernel (i j : P.frames) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatEnvelopeSchurKernel volume
    (exists_complexFibreFrozenChartEntry_envelope C σ hSmooth L P A H i j).choose_spec.2 ht ht1

def complexFibreFrozenResidualChartEntrySchurKernel (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
  measureHeatEnvelopeSchurKernel volume
    (exists_complexFibreFrozenResidualChartEntry_envelope C σ hSmooth L P A H i j).choose_spec.2 ht ht1

@[simp] theorem complexFibreFrozenChartEntrySchurKernel_kernel (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).kernel =
      complexFibreFrozenChartKernel C σ hSmooth L P A i j t := rfl

@[simp] theorem complexFibreFrozenResidualChartEntrySchurKernel_kernel (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenResidualChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).kernel =
      complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t := rfl

@[simp] theorem complexFibreFrozenChartEntrySchurKernel_rowConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).rowConstant =
      complexFibreFrozenChartEntryConstant C σ hSmooth L P A H i j := rfl

@[simp] theorem complexFibreFrozenChartEntrySchurKernel_columnConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).columnConstant =
      complexFibreFrozenChartEntryConstant C σ hSmooth L P A H i j := rfl

@[simp] theorem complexFibreFrozenResidualChartEntrySchurKernel_rowConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenResidualChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).rowConstant =
      complexFibreFrozenResidualChartEntryConstant C σ hSmooth L P A H i j / Real.sqrt t := rfl

@[simp] theorem complexFibreFrozenResidualChartEntrySchurKernel_columnConstant (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (complexFibreFrozenResidualChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).columnConstant =
      complexFibreFrozenResidualChartEntryConstant C σ hSmooth L P A H i j / Real.sqrt t := rfl

end ArithCoh.Archimedean
