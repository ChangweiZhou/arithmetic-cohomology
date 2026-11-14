module

public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffGraphColumns
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Archimedean.ChartSourceFrozenL2Continuity
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGraphMeasurability
public import RequestProject.Archimedean.HeatPositiveStrongAction
public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffResolventGraphConvolution
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity

/-! The selected local Volterra correction has a genuine original graph
witness, built from its actual compact columns and local residual series.
Its domain and derivative integrability follow from the original graph
relation and the genuine one- and two-endpoint half-power integrals. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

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
local notation "R" => complexFibreFrozenResidualReceivingMap 𝔛 P A H j
local notation "Q" => chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val)
  (A.positive j.val) ψ ψ hψ hψ
local notation "Φ" => chartHeatLocalResidualResolvent (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "b" => LD.Cr
local notation "g" => complexFibreCutoffGraphIntegral 𝔛 P A H j ψ ψ

local instance cutoffResolventGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance cutoffResolventGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance cutoffResolventInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance cutoffResolventDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreCutoffResolventComposition_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    IntegrableOn (fun s => Q (t-s) (Φ s u)) (Ioo 0 t) := by
  have hm := positiveStrongAction_shift_aestronglyMeasurable Q
    (fun w r hr => chartSourceFrozenOperatorTotal_continuousAt (A.weight j.val) (A.smooth j.val)
      (A.positive j.val) ψ ψ hψ hψ w hr)
    (fun s => Φ s u) t
    (chartHeatLocalResidualResolvent_aestronglyMeasurable (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u t htτ)
  let q := chartSourceFrozenSchurConstant (A.weight j.val) (A.smooth j.val) (A.positive j.val) ψ ψ hψ hψ
  have hq : 0 ≤ q := (chartSourceFrozenSchurConstant_pos (A.weight j.val) (A.smooth j.val)
    (A.positive j.val) ψ ψ hψ hψ).le
  apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (q*(2*b*‖u‖))).mono' hm
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  have hΦ := chartHeatLocalResidualResolvent_apply_norm_le (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u
    hs.1 (hs.2.le.trans htτ)
  have hQ : ‖Q (t-s)‖ ≤ q := by
    rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ (sub_pos.mpr hs.2)]
    exact chartSourceFrozenOperator_norm_le _ _ _ _ _ _ _ _ (sub_pos.mpr hs.2)
  calc
    _ ≤ ‖Q (t-s)‖ * ‖Φ s u‖ := (Q (t-s)).le_opNorm _
    _ ≤ q*((2*b*‖u‖)*(Real.sqrt s)⁻¹) :=
      mul_le_mul hQ hΦ (norm_nonneg _) hq
    _ = _ := by ring

def complexFibreCutoffResolventGraphIntegrand (t : ℝ) (u : ChartL2) (s : ℝ) : G :=
  g (t-s) (Φ s u)

theorem complexFibreCutoffResolventGraphIntegrand_input
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (t : ℝ) (u : ChartL2) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    J (complexFibreCutoffResolventGraphIntegrand 𝔛 P A H j ψ hψ LD t u s) =
      R (Q (t-s) (Φ s u)) := by
  rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ (sub_pos.mpr hs.2)]
  exact complexFibreCutoffGraphIntegral_input 𝔛 P A H j ψ ψ hψ hψ hψsupport
    (sub_pos.mpr hs.2) _

theorem complexFibreCutoffResolventGraphIntegrand_integrable
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    IntegrableOn (complexFibreCutoffResolventGraphIntegrand 𝔛 P A H j ψ hψ LD t u) (Ioo 0 t) ∧
      IntegrableOn (fun s => D (complexFibreCutoffResolventGraphIntegrand 𝔛 P A H j ψ hψ LD t u s))
        (Ioo 0 t) := by
  let v := complexFibreCutoffResolventGraphIntegrand 𝔛 P A H j ψ hψ LD t u
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hq := complexFibreCutoffResolventComposition_integrable 𝔛 P A H j ψ hψ LD ht htτ u
  have hJ : Integrable (fun s => J (v s)) μ := by
    apply ((R).integrable_comp hq).congr
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      (complexFibreCutoffResolventGraphIntegrand_input 𝔛 P A H j ψ hψ LD hψsupport t u hs).symm
  have hvm : AEStronglyMeasurable v μ :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input 𝔛 P A H μ v).mpr
      hJ.aestronglyMeasurable
  obtain ⟨B,hB,hbound⟩ := exists_complexFibreCutoffGraphIntegral_derivative_bound
    𝔛 P A H j ψ ψ hψ
  have hmajorant : IntegrableOn
      (fun s : ℝ => (1+(Real.sqrt (t-s))⁻¹)*(Real.sqrt s)⁻¹) (Ioo 0 t) := by
    simpa only [add_mul,one_mul] using
      (integrableOn_chartHeatTime_inv_sqrt ht).add (integrableOn_chartHeatTime_inv_sqrt_pair ht)
  have hd : Integrable (fun s => D (v s)) μ := by
    apply (hmajorant.const_mul (B*(2*b*‖u‖))).mono'
      ((D).continuous.comp_aestronglyMeasurable hvm)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    have hΦ := chartHeatLocalResidualResolvent_apply_norm_le (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u
      hs.1 (hs.2.le.trans htτ)
    calc
      _ ≤ B*(1+1/Real.sqrt (t-s))*‖Φ s u‖ := hbound (t-s) (sub_pos.mpr hs.2) _
      _ ≤ B*(1+1/Real.sqrt (t-s))*((2*b*‖u‖)*(Real.sqrt s)⁻¹) :=
        mul_le_mul_of_nonneg_left hΦ (by positivity)
      _ = _ := by simp only [one_div]; ring
  exact ⟨complexFibreIntegratedGraph_integrable_of_components 𝔛 P A H μ v hvm hJ hd,hd⟩

def complexFibreCutoffResolventGraphConvolution (t : ℝ) (u : ChartL2) : G :=
  ∫ s in Ioo 0 t, complexFibreCutoffResolventGraphIntegrand 𝔛 P A H j ψ hψ LD t u s

theorem complexFibreCutoffResolventGraphConvolution_input
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    J (complexFibreCutoffResolventGraphConvolution 𝔛 P A H j ψ hψ LD t u) =
      R (∫ s in Ioo 0 t, Q (t-s) (Φ s u)) := by
  have hg := (complexFibreCutoffResolventGraphIntegrand_integrable 𝔛 P A H j ψ hψ LD
    hψsupport ht htτ u).1
  have hq := complexFibreCutoffResolventComposition_integrable 𝔛 P A H j ψ hψ LD ht htτ u
  rw [complexFibreCutoffResolventGraphConvolution,
    ← (J).integral_comp_comm hg, ← (R).integral_comp_comm hq]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  exact complexFibreCutoffResolventGraphIntegrand_input 𝔛 P A H j ψ hψ LD hψsupport t u hs

theorem complexFibreCutoffCorrectedGraph_input
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    J (g t u - complexFibreCutoffResolventGraphConvolution 𝔛 P A H j ψ hψ LD t u) =
      R (Q t u - ∫ s in Ioo 0 t, Q (t-s) (Φ s u)) := by
  rw [map_sub,
    complexFibreCutoffGraphIntegral_input 𝔛 P A H j ψ ψ hψ hψ hψsupport ht u,
    complexFibreCutoffResolventGraphConvolution_input 𝔛 P A H j ψ hψ LD hψsupport ht htτ u,
    map_sub, chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ ht]

end ArithCoh.Archimedean.AtlasPort.UHG.L