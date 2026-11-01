module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSeriesBounds

/-! Every corrected counted receiving row retains its original partition
factor. In particular, a zero partition weight annihilates the full row,
including every term of the literal Volterra correction. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance correctedKernelWeightZeroIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H

theorem complexFibreFrozenChartKernel_eq_zero_of_weight_eq_zero
    (i j : P.frames) {x : ℂ}
    (hx : P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) = 0)
    (t : ℝ) (y : ℂ) :
    complexFibreFrozenChartKernel 𝔛 P A i j t x y = 0 := by
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport,
    hx, Complex.ofReal_zero, zero_mul, ite_self]

theorem complexFibreFrozenCorrectedCountedKernel_eq_zero_of_weight_eq_zero
    (i : P.frames) {x : ℂ}
    (hx : P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) = 0)
    (t : ℝ) (y : P.frames × ℂ) :
    measureHeatCorrectedKernel μ Q E t (i,x) y = 0 := by
  have hQ (s : ℝ) (z : P.frames × ℂ) : Q s (i,x) z = 0 :=
    complexFibreFrozenChartKernel_eq_zero_of_weight_eq_zero 𝔛 P A i z.1 hx s z.2
  simp only [measureHeatCorrectedKernel, measureHeatParametrixTerm,
    measureHeatConvolution, spatialKernelCompose, hQ, zero_mul,
    integral_zero, tsum_zero, sub_zero]

end ArithCoh.Archimedean.AtlasPort