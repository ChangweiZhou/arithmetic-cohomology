module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualChartFamily
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualResolventContinuity

/-! The true finite-array residual composed with the actual Volterra
resolvent. Positive-time strong action and the two derived half-power bounds
supply Bochner integrability, including absolute integrability on a triangle. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "E" => complexFibreFrozenResidualChartFamily 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H

theorem complexFibreFrozenResidualResolvent_convolution_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun s => E (t - s) (Φ s u)) (Ioo 0 t) := by
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
  apply complexFibreFrozenResidualChartFamily_shift_integrable 𝔛 P A H
    (fun s => Φ s u) ht
    (htτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable 𝔛 P A H u t htτ)
    (M := ((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖) (by positivity)
  intro s hs
  exact complexFibreFrozenResidualResolvent_apply_norm_le 𝔛 P A H u hs.1
    (hs.2.le.trans htτ)

theorem complexFibreFrozenResidualResolvent_triangle_integrable
    {T : ℝ} (hTτ : T ≤ τ) (u : P.frames → ChartL2) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E (p.1 - p.2) (Φ p.2 u) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  have hb := (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le
  apply complexFibreFrozenResidualChartFamily_triangle_integrable 𝔛 P A H
    (fun s => Φ s u)
    (hTτ.trans (complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H))
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable 𝔛 P A H u T hTτ)
    (M := ((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖) (by positivity)
  intro s hs
  exact complexFibreFrozenResidualResolvent_apply_norm_le 𝔛 P A H u hs.1
    (hs.2.le.trans hTτ)

end ArithCoh.Archimedean.AtlasPort