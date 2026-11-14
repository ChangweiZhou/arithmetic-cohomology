module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedSpectralHeatUniqueness
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! Identify the actual corrected array on every array input by the genuine
original weak uniqueness theorem. Its received initial value is R M u.
The proved left projection range then gives C Heat(t) R M, without a right
range or orthogonality assumption. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "C₀" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "M" => complexFibreFrozenChartMultiplier 𝔛 P
local notation "Proj" => complexFibreFrozenChartProjection 𝔛 P A H
local notation "Q" => complexFibreFrozenChartKernelOperator 𝔛 P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED
local notation "GK" => complexFibreFrozenCorrectedReceivedArrayGraph 𝔛 P A H ED
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenCorrectedReceivedArrayGraph_derivative_intervalIntegrable
    (u : P.frames → ChartL2) {t : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) :
    IntervalIntegrable (fun s => D (GK s u)) volume 0 t := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    exact IntervalIntegrable.refl
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).2
      (complexFibreFrozenCorrectedReceivedArrayGraph_derivative_integrableOn 𝔛 P A H ED hpos htτ u)

theorem complexFibreFrozenCorrectedReceivedArrayTrajectory_integrated_smooth_test
    (v : ComplexFibreLineEnergySection 𝔛 P A H) (u : P.frames → ChartL2)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ⟪emb v, (if t = 0 then R (M u) else R (Q t u - Correction t u))⟫_ℂ =
      ⟪emb v, R (M u)⟫_ℂ - ∫ s in (0 : ℝ)..t, ⟪ds v, D (GK s u)⟫_ℂ := by
  by_cases hzero : t = 0
  · subst t
    simp
  · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    rw [if_neg hzero, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact complexFibreFrozenCorrectedReceivedArray_integrated_smooth_test 𝔛 P A H ED v u hpos ht.2

theorem complexFibreFrozenCorrectedReceivedArrayTrajectory_eq_integratedHeat
    (u : P.frames → ChartL2) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (if t = 0 then R (M u) else R (Q t u - Correction t u)) = Heat t (R (M u)) := by
  have h := complexFibreIntegratedHeatReal_unique_of_integrated_smooth_tests 𝔛 P A H
    (fun s : ℝ => if s = 0 then R (M u) else R (Q s u - Correction s u))
    (fun s => D (GK s u))
    (complexFibreFrozenCorrectedReceivedArrayTrajectory_continuousOn 𝔛 P A H ED u)
    (fun s hs => by
      simpa only [if_neg (ne_of_gt hs.1)] using
        complexFibreFrozenCorrectedReceivedArray_mem_originalGraph 𝔛 P A H ED hs.1 hs.2 u)
    (fun s hs => complexFibreFrozenCorrectedReceivedArrayGraph_derivative_intervalIntegrable 𝔛 P A H ED u hs.1 hs.2)
    (fun s hs v => by
      simpa only [if_pos rfl] using
        complexFibreFrozenCorrectedReceivedArrayTrajectory_integrated_smooth_test 𝔛 P A H ED v u hs)
    ht
  simpa only [if_pos rfl] using h

theorem complexFibreFrozenCorrectedReceivedArray_eq_integratedHeat
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    R (Q t u - Correction t u) = Heat t (R (M u)) := by
  simpa only [if_neg (ne_of_gt ht)] using
    complexFibreFrozenCorrectedReceivedArrayTrajectory_eq_integratedHeat 𝔛 P A H ED u ⟨ht.le, htτ⟩

theorem complexFibreFrozenCorrectedArray_eq_integratedHeat
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    Q t u - Correction t u = C₀ (Heat t (R (M u))) := by
  have hp : C₀ (R (Q t u - Correction t u)) = Q t u - Correction t u := by
    change Proj (Q t u - Correction t u) = _
    rw [map_sub, complexFibreFrozenChartProjection_kernel,
      complexFibreFrozenChartProjection_correction 𝔛 P A H ED ht htτ u]
  calc
    _ = C₀ (R (Q t u - Correction t u)) := hp.symm
    _ = _ := congrArg C₀ (complexFibreFrozenCorrectedReceivedArray_eq_integratedHeat 𝔛 P A H ED ht htτ u)

end ArithCoh.Archimedean.AtlasPort.UHG