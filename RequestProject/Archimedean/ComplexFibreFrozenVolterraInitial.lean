module

public import RequestProject.Archimedean.ComplexFibreFrozenVolterraCorrection

/-! The literal counted Volterra correction vanishes in operator norm at
time zero on the actual finite chart product. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenVolterraInitialPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "B" => complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

theorem complexFibreFrozenVolterraCorrectionArray_norm_le_all (t : ℝ) :
    ‖complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H t‖ ≤
      ((Fintype.card P.frames : ℝ) * (4 * B * b)) * Real.sqrt t := by
  classical
  by_cases ht : 0 < t ∧ t ≤ τ
  · exact complexFibreFrozenVolterraCorrectionArray_norm_le C σ hSmooth L P A H t ht.1 ht.2
  · rw [complexFibreFrozenVolterraCorrectionArray, dif_neg ht, norm_zero]
    have hB := complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H
    have hb := complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H
    positivity

theorem tendsto_complexFibreFrozenVolterraCorrectionArray_zero :
    Tendsto (complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ =>
      ((Fintype.card P.frames : ℝ) * (4 * B * b)) * Real.sqrt t) :=
    continuous_const.mul Real.continuous_sqrt
  apply squeeze_zero_norm' (Eventually.of_forall
    (complexFibreFrozenVolterraCorrectionArray_norm_le_all C σ hSmooth L P A H))
  simpa only [Real.sqrt_zero, mul_zero] using hc.tendsto 0

end ArithCoh.Archimedean
