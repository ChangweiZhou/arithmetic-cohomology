module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection

/-! The actual original corrected operator has the literal Duhamel form.
The proved left projection range of Phi identifies the received array
integrand with the original Q0 action. All time integrals are genuine
Bochner integrals obtained from the actual finite-array estimates. -/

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

local instance frozenCorrectedDuhamelComplexSpace :
    NormedSpace ℂ (ComplexFibreLineL2 𝔛 P A H) := inferInstance
local instance frozenCorrectedDuhamelRealSpace :
    NormedSpace ℝ (ComplexFibreLineL2 𝔛 P A H) := inferInstance

local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "J" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "Q" => complexFibreFrozenChartKernelOperator 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualResolvent 𝔛 P A H ED
local notation "Ξ" => complexFibreFrozenOriginalResolvent 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenChartKernelOperator_received_resolvent
    (t : ℝ) {s : ℝ} (hs : 0 < s) (hsτ : s ≤ τ) (u : P.frames → ChartL2) :
    R (Q t (Φ s u)) = Q₀ t (R (Φ s u)) := by
  have hp := complexFibreFrozenChartProjection_resolvent 𝔛 P A H ED hs hsτ u
  change J (R (Φ s u)) = Φ s u at hp
  change R (J (R (complexFibreFrozenChartDiagonal 𝔛 P A t (Φ s u)))) =
    R (complexFibreFrozenChartDiagonal 𝔛 P A t (J (R (Φ s u))))
  rw [complexFibreFiniteChartSynthesis_coordinates, hp]

theorem complexFibreFrozenOriginalResolvent_forcing_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ)
    (f : ComplexFibreLineL2 𝔛 P A H) :
    IntegrableOn (fun s => Q₀ (t - s) (Ξ s f)) (Ioo 0 t) := by
  have hi := (complexFibreFiniteChartSynthesis 𝔛 P A H).integrable_comp
    (complexFibreFrozenChartResolvent_convolution_integrable 𝔛 P A H ED ht htτ (J f))
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact complexFibreFrozenChartKernelOperator_received_resolvent 𝔛 P A H ED
    (t - s) hs.1 (hs.2.le.trans htτ) (J f)

theorem complexFibreFrozenCorrectedOperator_eq_duhamel
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ)
    (f : ComplexFibreLineL2 𝔛 P A H) :
    complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f =
      Q₀ t f - ∫ s in Ioo 0 t, Q₀ (t - s) (Ξ s f) := by
  have hi := complexFibreFrozenChartResolvent_convolution_integrable 𝔛 P A H ED ht htτ (J f)
  have hc : R (complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED t (J f)) =
      ∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s (J f))) := by
    rw [complexFibreFrozenVolterraCorrectionArray_eq_convolution 𝔛 P A H ED ht htτ (J f),
      ← (complexFibreFiniteChartSynthesis 𝔛 P A H).integral_comp_comm hi]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change R (Q (t - s) (Φ s (J f))) = Q₀ (t - s) (R (Φ s (J f)))
    exact complexFibreFrozenChartKernelOperator_received_resolvent 𝔛 P A H ED
      (t - s) hs.1 (hs.2.le.trans htτ) (J f)
  change Q₀ t f - R (complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED t (J f)) = _
  rw [hc]
  simp only [complexFibreFrozenOriginalResolvent_apply]

end ArithCoh.Archimedean.AtlasPort.UHG