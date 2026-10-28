module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Archimedean.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator

/-! Receive the actual array resolvent and correction identities on an
arbitrary array input. The forcing is the literal R(Phi(s)u); the residual
inhomogeneity is R(E(s)u). Only the proved left range law P Phi = Phi is
used to identify the integrands with the original Q0 and E0 actions. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedArrayDuhamelPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "b" => ED.b

local instance receivedArrayDuhamelReal :
    NormedSpace ℝ (ComplexFibreLineL2 C σ hSmooth L P A H) := inferInstance

theorem complexFibreFrozenReceivedArrayResolvent_aestronglyMeasurable
    (u : P.frames → ChartL2) (T : ℝ) (hTτ : T ≤ τ) :
    AEStronglyMeasurable (fun s => R (Φ s u)) (volume.restrict (Ioo 0 T)) :=
  (R).continuous.comp_aestronglyMeasurable
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable C σ hSmooth L P A H ED u T hTτ)

theorem complexFibreFrozenReceivedArrayResolvent_integrableOn
    (u : P.frames → ChartL2) {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) :
    IntegrableOn (fun s => R (Φ s u)) (Ioo 0 T) :=
  (R).integrable_comp
    (complexFibreFrozenResidualResolvent_integrableOn C σ hSmooth L P A H ED u hT hTτ)

theorem complexFibreFrozenReceivedArrayResolvent_norm_le
    (u : P.frames → ChartL2) {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ‖R (Φ t u)‖ ≤
      (‖R‖ * (((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖)) * (Real.sqrt t)⁻¹ := by
  calc
    _ ≤ ‖R‖ * ‖Φ t u‖ := (R).le_opNorm _
    _ ≤ ‖R‖ * ((((Fintype.card P.frames : ℝ) * (2 * b)) * ‖u‖) * (Real.sqrt t)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (complexFibreFrozenResidualResolvent_apply_norm_le C σ hSmooth L P A H ED u ht htτ)
        (norm_nonneg (complexFibreFiniteChartSynthesis C σ hSmooth L P A H))
    _ = _ := by ring

theorem complexFibreFrozenReceivedArrayResolvent_heat_convolution_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun s => Q₀ (t - s) (R (Φ s u))) (Ioo 0 t) := by
  have hi := (R).integrable_comp
    (complexFibreFrozenChartResolvent_convolution_integrable C σ hSmooth L P A H ED ht htτ u)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact complexFibreFrozenChartKernelOperator_received_resolvent C σ hSmooth L P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) u

theorem complexFibreFrozenReceivedArrayResolvent_residual_convolution_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun s => E₀ (t - s) (R (Φ s u))) (Ioo 0 t) := by
  have hi := (R).integrable_comp
    (complexFibreFrozenResidualResolvent_convolution_integrable C σ hSmooth L P A H ED ht htτ u)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact complexFibreFrozenResidualChartFamily_received_resolvent C σ hSmooth L P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) u

theorem complexFibreFrozenReceivedArrayResolvent_triangle_integrable
    {T : ℝ} (hTτ : T ≤ τ) (u : P.frames → ChartL2) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then E₀ (p.1 - p.2) (R (Φ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  have hi := (R).integrable_comp
    (complexFibreFrozenResidualResolvent_triangle_integrable C σ hSmooth L P A H ED hTτ u)
  have hs : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))),
      p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  apply hi.congr
  filter_upwards [hs] with p hp
  change R (if p.2 < p.1 then E (p.1 - p.2) (Φ p.2 u) else 0) =
    if p.2 < p.1 then E₀ (p.1 - p.2) (R (Φ p.2 u)) else 0
  by_cases hlt : p.2 < p.1
  · simp only [if_pos hlt]
    exact complexFibreFrozenResidualChartFamily_received_resolvent C σ hSmooth L P A H ED
      (p.1 - p.2) hp.1 (hp.2.le.trans hTτ) u
  · simp only [if_neg hlt, map_zero]

theorem complexFibreFrozenReceivedArrayResolvent_left_equation
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    R (Φ t u) = R (E t u) - ∫ s in Ioo 0 t, E₀ (t - s) (R (Φ s u)) := by
  have hi := complexFibreFrozenResidualResolvent_convolution_integrable C σ hSmooth L P A H ED ht htτ u
  have hv := congrArg (fun w : P.frames → ChartL2 => R w)
    (complexFibreFrozenResidualResolvent_vector_equation C σ hSmooth L P A H ED ht htτ u)
  change R (Φ t u) = R (E t u - ∫ s in Ioo 0 t, E (t - s) (Φ s u)) at hv
  rw [map_sub, ← (R).integral_comp_comm hi] at hv
  refine hv.trans ?_
  apply congrArg (fun w => R (E t u) - w)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change R (E (t - s) (Φ s u)) = E₀ (t - s) (R (Φ s u))
  exact complexFibreFrozenResidualChartFamily_received_resolvent C σ hSmooth L P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) u

theorem complexFibreFrozenReceivedArrayCorrection_eq_convolution
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    R (Correction t u) = ∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u)) := by
  have hi := complexFibreFrozenChartResolvent_convolution_integrable C σ hSmooth L P A H ED ht htτ u
  rw [complexFibreFrozenVolterraCorrectionArray_eq_convolution C σ hSmooth L P A H ED ht htτ u,
    ← (R).integral_comp_comm hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change R (Q (t - s) (Φ s u)) = Q₀ (t - s) (R (Φ s u))
  exact complexFibreFrozenChartKernelOperator_received_resolvent C σ hSmooth L P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) u

theorem complexFibreFrozenReceivedArray_eq_duhamel
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    R (Q t u - Correction t u) =
      R (Q t u) - ∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u)) := by
  rw [map_sub, complexFibreFrozenReceivedArrayCorrection_eq_convolution C σ hSmooth L P A H ED ht htτ u]

end ArithCoh.Archimedean.UHG