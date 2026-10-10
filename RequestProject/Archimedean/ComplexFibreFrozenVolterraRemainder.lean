module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolvent
public import RequestProject.Archimedean.HeatKernelParametrixRemainder

/-! The actual finite-chart corrected kernel has its literal three-term
expansion and a uniform square-root tail. The right-associated second
correction is retained exactly; heat-kernel identification remains separate. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenVolterraRemainderPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenVolterraRemainderIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

def complexFibreFrozenChartEnvelopeConstant : ℝ :=
  Classical.choose (exists_complexFibreFrozenCountedChartKernel_envelope C σ hSmooth L P A H)

theorem complexFibreFrozenChartEnvelopeConstant_pos :
    0 < complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H :=
  (Classical.choose_spec (exists_complexFibreFrozenCountedChartKernel_envelope C σ hSmooth L P A H)).1

theorem complexFibreFrozenCounted_envelope :
    MeasureHeatKernelEnvelope μ Q
      (fun _ => complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H) 1 :=
  (Classical.choose_spec (exists_complexFibreFrozenCountedChartKernel_envelope C σ hSmooth L P A H)).2

def complexFibreFrozenCorrectedCountedKernel :
    ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  measureHeatCorrectedKernel μ Q E

def complexFibreFrozenCountedTail :
    ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  measureHeatParametrixTail μ Q E 2

def complexFibreFrozenCountedTailConstant : ℝ :=
  32 * Real.pi ^ 2 * complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H * b ^ 3

theorem complexFibreFrozenCountedTailConstant_pos :
    0 < complexFibreFrozenCountedTailConstant C σ hSmooth L P A H := by
  have hB := complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H
  unfold complexFibreFrozenCountedTailConstant
  positivity

theorem complexFibreFrozenCorrectedCountedKernel_expansion
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (x y : P.frames × ℂ) :
    complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H t x y =
      Q t x y - measureHeatConvolution μ Q E t x y +
        measureHeatConvolution μ Q (measureHeatConvolution μ E E) t x y -
          complexFibreFrozenCountedTail C σ hSmooth L P A H t x y := by
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H)
  have hq := complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H t htτ
  exact measureHeatCorrectedKernel_eq_three_sub_tail μ
    (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenCounted_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H)
    ht ht1 (lt_of_le_of_lt hq (by norm_num)) x y

theorem complexFibreFrozenCountedTail_norm_le
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (x y : P.frames × ℂ) :
    ‖complexFibreFrozenCountedTail C σ hSmooth L P A H t x y‖ ≤
      complexFibreFrozenCountedTailConstant C σ hSmooth L P A H * Real.sqrt t :=
  norm_measureHeatParametrixTail_two_le μ
    (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenCounted_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))
    (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H t htτ) x y

end ArithCoh.Archimedean
