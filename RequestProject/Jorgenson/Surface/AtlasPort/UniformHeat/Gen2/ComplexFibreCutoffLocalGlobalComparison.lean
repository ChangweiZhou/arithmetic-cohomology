module

public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffCorrectedGraph
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatInhomogeneousComparison
public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffLocalGlobalComparison
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffCorrectedGraph
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffCorrectedWeakDefect
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffResolventDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreCutoffResolventGraphConvolution
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatInhomogeneousComparison

/-! The actual received local corrected Schur action differs from the original
heat action by the heat convolution of its literal multiplier defect.
This is a consequence of the genuine graph-test equation and uniqueness. -/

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
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "R" => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "τglobal" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "b" => LD.Cr
local notation "M" => chartCutoffL2Multiplier ψ ψ hψ hψ
local notation "Kl" => chartHeatLocalCorrectedOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "F" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "GK" => complexFibreCutoffCorrectedGraph 𝔛 P A H j ψ hψ LD
local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A

local instance cutoffLocalGlobalInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance cutoffLocalGlobalDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreCutoffCorrectedOperator_eq_heat_add_defect
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htlocal : t ≤ τlocal) (htglobal : t ≤ τglobal) (u : ChartL2) :
    R (Kl t u) = Heat t (R (M u)) +
      ∫ s in Ioo 0 t, Heat (t-s) (R (F s u)) := by
  let w : ℝ → X := fun r => if r = 0 then R (M u) else R (Kl r u)
  let d : ℝ → Y := fun r => D (GK r u)
  let forcing : ℝ → X := fun r => R (F r u)
  let N : ℝ := 4*‖R‖*b*‖u‖
  have hb := LD.Cr_nonneg
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hm : AEStronglyMeasurable forcing (volume.restrict (Ioo 0 t)) := by
    exact (R).continuous.comp_aestronglyMeasurable
      (chartHeatLocalVolterraDefectOperator_aestronglyMeasurable (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u t htlocal)
  have hbound : ∀ s ∈ Ioo 0 t, ‖forcing s‖ ≤ N / Real.sqrt s := by
    intro s hs
    have hF := chartHeatLocalVolterraDefectOperator_apply_norm_le (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
      hs.1 (hs.2.le.trans htlocal) u
    calc
      ‖forcing s‖ ≤ ‖R‖*‖F s u‖ := (R).le_opNorm _
      _ ≤ ‖R‖*((4*b*‖u‖)*(Real.sqrt s)⁻¹) :=
        mul_le_mul_of_nonneg_left hF (R).opNorm_nonneg
      _ = N / Real.sqrt s := by dsimp only [N]; rw [div_eq_mul_inv]; ring
  have hgraph : ∀ r ∈ Ioc 0 t, (w r, d r) ∈ (T).graph := by
    intro r hr
    change ((if r = 0 then R (M u) else R (Kl r u)), D (GK r u)) ∈ (T).graph
    rw [if_neg (ne_of_gt hr.1)]
    exact complexFibreCutoffCorrected_mem_originalGraph 𝔛 P A H j ψ hψ LD
      hψsupport hr.1 (hr.2.trans htlocal) u
  have hd : IntegrableOn d (Ioo 0 t) :=
    complexFibreCutoffCorrectedGraph_derivative_integrableOn 𝔛 P A H j ψ hψ LD
      hψsupport ht htlocal u
  have heq : ∀ r ∈ Ioc 0 t,
      ∀ v : ComplexFibreLineEnergySection 𝔛 P A H,
        ⟪emb v, w r⟫_ℂ = ⟪emb v, w 0⟫_ℂ +
          ∫ s in Ioo 0 r, ⟪emb v, forcing s⟫_ℂ - ⟪ds v, d s⟫_ℂ := by
    intro r hr v
    simp only [w, if_neg (ne_of_gt hr.1), if_pos rfl]
    exact complexFibreCutoffCorrected_integrated_energy_test 𝔛 P A H j ψ hψ LD
      hψsupport v hr.1 (hr.2.trans htlocal) u
  have h := complexFibreIntegratedHeatReal_eq_duhamel_of_integrable_graph_tests
    𝔛 P A H ED w d forcing hN ht htglobal hm hbound hgraph hd heq
      (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩)
  simpa only [w, if_neg (ne_of_gt ht), if_pos rfl] using h

end ArithCoh.Archimedean.AtlasPort.UHG.L