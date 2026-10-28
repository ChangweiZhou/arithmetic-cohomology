module

public import RequestProject.Archimedean.ComplexFibreFrozenVolterraRemainder
public import RequestProject.Archimedean.ComplexFibreFrozenCountedSquareIntegrability
public import RequestProject.Archimedean.HeatKernelCorrectedSchurSquare
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The actual corrected counted kernel has finite target support, a
genuine L2 Schur action, and an exact basis-square sum on counted-plane L2.
No identification with the original global heat family is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedCountedSquarePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance correctedCountedSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "B" => ED.B
local notation "b" => ED.b
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "D" => complexFibreFrozenCountedTargetSupport C σ hSmooth L P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

def complexFibreFrozenCorrectedCountedSchur (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    L2SchurKernel μ μ :=
  measureHeatCorrectedSchurKernel μ
    (ED.B_pos).le
    (ED.b_pos).le
    (ED.envQ)
    (ED.envE)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ)
      (by norm_num))

theorem complexFibreFrozenCorrectedCountedSchur_kernel
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t ht htτ).kernel = Hcorr t :=
  measureHeatCorrectedSchurKernel_kernel μ _ _ _ _ _ _ _

def complexFibreFrozenCorrectedCountedSquareBound (t : ℝ) : ℝ :=
  ((B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹) *
    (B + (2*B*b*Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹)) * (μ).real D

theorem complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    MemLp (Function.uncurry (Hcorr t)) 2 ((μ).prod μ) ∧
      (∫ z : (P.frames × ℂ) × (P.frames × ℂ), ‖Hcorr t z.1 z.2‖^2 ∂(μ).prod μ) ≤
        complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H ED t :=
  measureHeatCorrectedKernel_memLp_two_of_finite_target_support μ
    (ED.B_pos).le
    (ED.b_pos).le
    (ED.envQ)
    (ED.envE)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
    (lt_of_le_of_lt (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ)
      (by norm_num))
    (complexFibreFrozenCountedTargetSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenCountedTargetSupport_measure_ne_top C σ hSmooth L P)
    (fun x hx s z => complexFibreFrozenCountedChartKernel_target_zero C σ hSmooth L P A s hx z)

end ArithCoh.Archimedean.UHG