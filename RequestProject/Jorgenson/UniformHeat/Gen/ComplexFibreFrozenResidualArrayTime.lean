module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualChartFamily
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Archimedean.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity

/-! The true finite-array residual composed with the actual Volterra
resolvent. Positive-time strong action and the two derived half-power bounds
supply Bochner integrability, including absolute integrability on a triangle. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualArrayTimePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "b" => ED.b

theorem complexFibreFrozenResidualResolvent_convolution_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun s => E (t - s) (Φ s u)) (Ioo 0 t) := by
  have hb := (ED.b_pos).le
  apply complexFibreFrozenResidualChartFamily_shift_integrable C σ hSmooth L P A H
    (fun s => Φ s u) ht
    (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable C σ hSmooth L P A H ED u t htτ)
    (M := ((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖) (by positivity)
  intro s hs
  exact complexFibreFrozenResidualResolvent_apply_norm_le C σ hSmooth L P A H ED u hs.1
    (hs.2.le.trans htτ)

theorem complexFibreFrozenResidualResolvent_triangle_integrable
    {T : ℝ} (hTτ : T ≤ τ) (u : P.frames → ChartL2) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (p.1 - p.2) (Φ p.2 u) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  have hb := (ED.b_pos).le
  apply complexFibreFrozenResidualChartFamily_triangle_integrable C σ hSmooth L P A H
    (fun s => Φ s u)
    (hTτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable C σ hSmooth L P A H ED u T hTτ)
    (M := ((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖) (by positivity)
  intro s hs
  exact complexFibreFrozenResidualResolvent_apply_norm_le C σ hSmooth L P A H ED u hs.1
    (hs.2.le.trans hTτ)

end ArithCoh.Archimedean.UHG