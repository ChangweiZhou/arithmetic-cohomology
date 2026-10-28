module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualResolvent
public import RequestProject.Archimedean.HeatKernelParametrixRemainder

/-! The actual finite-chart corrected kernel has its literal three-term
expansion and a uniform square-root tail. The right-associated second
correction is retained exactly; heat-kernel identification remains separate. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance frozenVolterraRemainderIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H

def complexFibreFrozenChartEnvelopeConstant : ℝ :=
  Classical.choose (exists_complexFibreFrozenCountedChartKernel_envelope 𝔛 P A H)

theorem complexFibreFrozenChartEnvelopeConstant_pos :
    0 < complexFibreFrozenChartEnvelopeConstant 𝔛 P A H :=
  (Classical.choose_spec (exists_complexFibreFrozenCountedChartKernel_envelope 𝔛 P A H)).1

theorem complexFibreFrozenCounted_envelope :
    MeasureHeatKernelEnvelope μ Q
      (fun _ => complexFibreFrozenChartEnvelopeConstant 𝔛 P A H) 1 :=
  (Classical.choose_spec (exists_complexFibreFrozenCountedChartKernel_envelope 𝔛 P A H)).2

def complexFibreFrozenCorrectedCountedKernel :
    ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  measureHeatCorrectedKernel μ Q E

def complexFibreFrozenCountedTail :
    ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  measureHeatParametrixTail μ Q E 2

def complexFibreFrozenCountedTailConstant : ℝ :=
  32 * Real.pi ^ 2 * complexFibreFrozenChartEnvelopeConstant 𝔛 P A H * b ^ 3

theorem complexFibreFrozenCountedTailConstant_pos :
    0 < complexFibreFrozenCountedTailConstant 𝔛 P A H := by
  have hB := complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H
  have hb := complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H
  unfold complexFibreFrozenCountedTailConstant
  positivity

theorem complexFibreFrozenCorrectedCountedKernel_expansion
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (x y : P.frames × ℂ) :
    complexFibreFrozenCorrectedCountedKernel 𝔛 P A H t x y =
      Q t x y - measureHeatConvolution μ Q E t x y +
        measureHeatConvolution μ Q (measureHeatConvolution μ E E) t x y -
          complexFibreFrozenCountedTail 𝔛 P A H t x y := by
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H)
  have hq := complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ
  exact measureHeatCorrectedKernel_eq_three_sub_tail μ
    (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenCounted_envelope 𝔛 P A H)
    (complexFibreFrozenResidualCounted_envelope 𝔛 P A H)
    ht ht1 (lt_of_le_of_lt hq (by norm_num)) x y

theorem complexFibreFrozenCountedTail_norm_le
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (x y : P.frames × ℂ) :
    ‖complexFibreFrozenCountedTail 𝔛 P A H t x y‖ ≤
      complexFibreFrozenCountedTailConstant 𝔛 P A H * Real.sqrt t :=
  norm_measureHeatParametrixTail_two_le μ
    (complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
    (complexFibreFrozenCounted_envelope 𝔛 P A H)
    (complexFibreFrozenResidualCounted_envelope 𝔛 P A H)
    ht (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    (complexFibreFrozenResidualResolventTime_small 𝔛 P A H t htτ) x y

end ArithCoh.Archimedean.AtlasPort