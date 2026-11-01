module

public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffCorrectedWeakDefect
public import RequestProject.Archimedean.ChartHeatLocalCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffCorrectedGraph
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffCorrectedWeakDefect
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffResolventDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffResolventGraphConvolution

/-! The literal local full-Volterra Schur action, received in the original
line completion, has its actual graph derivative and the exact energy-test
forcing equation. The initial multiplier remains psi squared. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "R" => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
local notation "Q" => chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val)
  (A.positive j.val) ψ ψ hψ hψ
local notation "Φ" => chartHeatLocalResidualResolvent (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "M" => chartCutoffL2Multiplier ψ ψ hψ hψ
local notation "g" => complexFibreCutoffGraphIntegral 𝔛 P A H j ψ ψ
local notation "Kg" => complexFibreCutoffResolventGraphConvolution 𝔛 P A H j ψ hψ LD
local notation "Kl" => chartHeatLocalCorrectedOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "F" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A

local instance cutoffCorrectedGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance cutoffCorrectedGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance cutoffCorrectedInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance cutoffCorrectedDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreCutoffCorrectedGraph (t : ℝ) (u : ChartL2) : G :=
  g t u - Kg t u

local notation "GK" => complexFibreCutoffCorrectedGraph 𝔛 P A H j ψ hψ LD

theorem complexFibreCutoffCorrectedGraph_input_operator
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    J (GK t u) = R (Kl t u) := by
  rw [chartHeatLocalCorrectedOperator_eq_duhamel (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD ht htτ u]
  exact complexFibreCutoffCorrectedGraph_input 𝔛 P A H j ψ hψ LD hψsupport ht htτ u

theorem complexFibreCutoffCorrectedGraph_derivative
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    D (GK t u) = D (g t u) - ∫ s in Ioo 0 t, D (g (t-s) (Φ s u)) := by
  have hi := (complexFibreCutoffResolventGraphIntegrand_integrable
    𝔛 P A H j ψ hψ LD hψsupport ht htτ u).1
  rw [complexFibreCutoffCorrectedGraph, map_sub,
    complexFibreCutoffResolventGraphConvolution, ← (D).integral_comp_comm hi]
  rfl

theorem complexFibreCutoffCorrected_mem_originalGraph
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    (R (Kl t u), D (GK t u)) ∈ (T).graph := by
  rw [← complexFibreCutoffCorrectedGraph_input_operator 𝔛 P A H j ψ hψ LD hψsupport ht htτ u,
    complexFibreIntegratedDbarOperator_graph]
  exact (GK t u).property

theorem complexFibreCutoffCorrectedGraph_derivative_integrableOn
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    IntegrableOn (fun r => D (GK r u)) (Ioo 0 t) := by
  apply ((complexFibreCutoffGraphIntegral_derivative_integrableOn
    𝔛 P A H j ψ ψ hψ hψ hψsupport u ht).sub
    (complexFibreCutoffResolvent_derivative_convolution_integrableOn
      𝔛 P A H j ψ hψ LD hψsupport ht htτ u)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (complexFibreCutoffCorrectedGraph_derivative
    𝔛 P A H j ψ hψ LD hψsupport hr.1 (hr.2.le.trans htτ) u).symm

theorem complexFibreCutoffCorrected_integrated_energy_test
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (v : ComplexFibreLineEnergySection 𝔛 P A H)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    ⟪emb v, R (Kl t u)⟫_ℂ = ⟪emb v, R (M u)⟫_ℂ +
      ∫ r in Ioo 0 t, ⟪emb v, R (F r u)⟫_ℂ - ⟪ds v, D (GK r u)⟫_ℂ := by
  let ℓ : X →L[ℂ] ℂ := innerSL ℂ (emb v)
  let m : Y →L[ℂ] ℂ := innerSL ℂ (ds v)
  have htest : ℓ (R (Q t u - ∫ s in Ioo 0 t, Q (t-s) (Φ s u))) =
      ℓ (R (M u)) -
        (∫ r in Ioo 0 t, m (D (g r u) - ∫ s in Ioo 0 r, D (g (r-s) (Φ s u)))) +
        ∫ r in Ioo 0 t, ℓ (R (F r u)) := by
    simpa only [complexFibreReceivingTestFunctional_apply, LinearEquiv.symm_apply_apply,
      innerSL_apply_apply] using
      complexFibreCutoffCorrected_integrated_defect_test 𝔛 P A H j ψ hψ LD hψsupport
        (complexFibreLineEnergySectionEquiv 𝔛 P A H v) ht htτ u
  rw [← chartHeatLocalCorrectedOperator_eq_duhamel (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD ht htτ u] at htest
  have hder : (∫ r in Ioo 0 t,
      m (D (g r u) - ∫ s in Ioo 0 r, D (g (r-s) (Φ s u)))) =
      ∫ r in Ioo 0 t, m (D (GK r u)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact congrArg m (complexFibreCutoffCorrectedGraph_derivative
      𝔛 P A H j ψ hψ LD hψsupport hr.1 (hr.2.le.trans htτ) u).symm
  rw [hder] at htest
  have hf : IntegrableOn (fun r => ℓ (R (F r u))) (Ioo 0 t) :=
    (ℓ.comp R).integrable_comp
    (chartHeatLocalVolterraDefectOperator_integrableOn (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u ht htτ)
  have hd := m.integrable_comp (complexFibreCutoffCorrectedGraph_derivative_integrableOn
    𝔛 P A H j ψ hψ LD hψsupport ht htτ u)
  change ℓ (R (Kl t u)) = ℓ (R (M u)) + ∫ r in Ioo 0 t, ℓ (R (F r u)) - m (D (GK r u))
  rw [integral_sub hf hd, htest]
  ring

end ArithCoh.Archimedean.AtlasPort.UHG.L