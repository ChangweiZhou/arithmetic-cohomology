module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds

/-! Every corrected counted receiving row retains its original partition
factor. In particular, a zero partition weight annihilates the full row,
including every term of the literal Volterra correction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedKernelWeightZeroPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedKernelWeightZeroIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H

theorem complexFibreFrozenChartKernel_eq_zero_of_weight_eq_zero
    (i j : P.frames) {x : ℂ}
    (hx : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) = 0)
    (t : ℝ) (y : ℂ) :
    complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y = 0 := by
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport,
    hx, Complex.ofReal_zero, zero_mul, ite_self]

theorem complexFibreFrozenCorrectedCountedKernel_eq_zero_of_weight_eq_zero
    (i : P.frames) {x : ℂ}
    (hx : P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) = 0)
    (t : ℝ) (y : P.frames × ℂ) :
    measureHeatCorrectedKernel μ Q E t (i,x) y = 0 := by
  have hQ (s : ℝ) (z : P.frames × ℂ) : Q s (i,x) z = 0 :=
    complexFibreFrozenChartKernel_eq_zero_of_weight_eq_zero C σ hSmooth L P A i z.1 hx s z.2
  simp only [measureHeatCorrectedKernel, measureHeatParametrixTerm,
    measureHeatConvolution, spatialKernelCompose, hQ, zero_mul,
    integral_zero, tsum_zero, sub_zero]

end ArithCoh.Archimedean
