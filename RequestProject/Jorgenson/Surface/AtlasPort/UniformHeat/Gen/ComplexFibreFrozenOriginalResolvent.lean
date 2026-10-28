module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteChartSynthesis
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity

/-! Fresh actual original forcing R Φ C.
The series, its finite Schur realization, its positive-time continuity and
its half-power estimate are all constructed in accepted producers. The
receiving map is the genuine larger-cutoff synthesis, with RC=id; no identity
or orthogonality of the ambient chart projection is used. Fresh Lean required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "C₀" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "b" => ED.b

def complexFibreFrozenOriginalResolvent (t : ℝ) : X →L[ℂ] X :=
  (R).comp ((Φ t).comp C₀)

@[simp] theorem complexFibreFrozenOriginalResolvent_apply (t : ℝ) (f : X) :
    complexFibreFrozenOriginalResolvent 𝔛 P A H ED t f = R (Φ t (C₀ f)) := rfl

theorem complexFibreFrozenOriginalResolvent_aestronglyMeasurable
    (f : X) (T : ℝ) (hT : T ≤ τ) :
    AEStronglyMeasurable
      (fun t => complexFibreFrozenOriginalResolvent 𝔛 P A H ED t f)
      (volume.restrict (Ioo 0 T)) :=
  (R).continuous.comp_aestronglyMeasurable
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable 𝔛 P A H ED (C₀ f) T hT)

theorem complexFibreFrozenOriginalResolvent_apply_norm_le
    (f : X) {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ‖complexFibreFrozenOriginalResolvent 𝔛 P A H ED t f‖ ≤
      (‖R‖ * ((Fintype.card P.frames : ℝ) * (2 * b)) * ‖C₀‖ * ‖f‖) *
        (Real.sqrt t)⁻¹ := by
  have hb : 0 < b := ED.b_pos
  have hn : 0 ≤ (Fintype.card P.frames : ℝ) * (2 * b) := by positivity
  change ‖R (Φ t (C₀ f))‖ ≤ _
  calc
    _ ≤ ‖R‖ * ‖Φ t (C₀ f)‖ := (R).le_opNorm _
    _ ≤ ‖R‖ * ((((Fintype.card P.frames : ℝ) * (2 * b)) * ‖C₀ f‖) *
        (Real.sqrt t)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (complexFibreFrozenResidualResolvent_apply_norm_le 𝔛 P A H ED (C₀ f) ht htτ)
        (R).opNorm_nonneg
    _ ≤ ‖R‖ * ((((Fintype.card P.frames : ℝ) * (2 * b)) * (‖C₀‖ * ‖f‖)) *
        (Real.sqrt t)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((C₀).le_opNorm f) hn) (by positivity)) (R).opNorm_nonneg
    _ = _ := by ring

theorem complexFibreFrozenOriginalResolvent_integrableOn
    (f : X) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ τ) :
    IntegrableOn
      (fun t => complexFibreFrozenOriginalResolvent 𝔛 P A H ED t f) (Ioo 0 T) :=
  (R).integrable_comp
    (complexFibreFrozenResidualResolvent_integrableOn 𝔛 P A H ED (C₀ f) hTpos hT)

end ArithCoh.Archimedean.AtlasPort.UHG