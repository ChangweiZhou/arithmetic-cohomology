module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenOriginalIntegratedEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Archimedean.HeatTestedVolterraCancellation
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator

/-! Derive the original corrected weak equation from the actual compact
column equation, original graph, genuine Duhamel identity, and proved left
resolvent equation. Every vector and triangle integrability input is derived
from the constructed families. No weak equation is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "G₀" => complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal 𝔛 P A H
local notation "Ξ" => complexFibreFrozenOriginalResolvent 𝔛 P A H ED
local notation "K₀" => complexFibreFrozenCorrectedOperator 𝔛 P A H ED
local notation "dK" => complexFibreFrozenCorrectedOriginalDerivative 𝔛 P A H ED
local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenCorrectedOperator_integrated_smooth_test
    (v : ComplexFibreLineEnergySection 𝔛 P A H) (u : X)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ⟪emb v, K₀ t u⟫_ℂ = ⟪emb v, u⟫_ℂ - ∫ s in Ioo 0 t, ⟪ds v, dK s u⟫_ℂ := by
  let ℓ := innerSL ℂ (emb v)
  let m := innerSL ℂ (ds v)
  let dq := fun r => D (G₀ r u)
  let dw := fun r => ∫ s in Ioo 0 r, D (G₀ (r - s) (Ξ s u))
  let eφ := fun r => ∫ s in Ioo 0 r, E₀ (r - s) (Ξ s u)
  have hdq : IntegrableOn dq (Ioo 0 t) := by
    apply (complexFibreFrozenHeatParametrixDerivativeOperator_integrableOn 𝔛 P A H u ht).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact complexFibreFrozenHeatParametrixDerivativeOperator_apply 𝔛 P A H hr.1 u
  have hdw : IntegrableOn dw (Ioo 0 t) :=
    complexFibreFrozenOriginalResolvent_derivative_convolution_integrableOn 𝔛 P A H ED ht htτ u
  have hφ := complexFibreFrozenOriginalResolvent_integrableOn 𝔛 P A H ED u ht htτ
  have hq := complexFibreFrozenOriginalResolvent_forcing_integrable 𝔛 P A H ED ht htτ u
  have hEt := complexFibreFrozenOriginalResolvent_triangle_integrable 𝔛 P A H ED htτ u
  have heφ : IntegrableOn eφ (Ioo 0 t) :=
    heatTimeTriangle_integrable_rows (fun r s => E₀ (r - s) (Ξ s u)) t hEt
  have hdp : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then m (D (G₀ (p.1 - p.2) (Ξ p.2 u))) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply (m.integrable_comp
      (complexFibreFrozenOriginalResolvent_derivative_triangle_integrable 𝔛 P A H ED ht htτ u)).congr
    exact Eventually.of_forall fun p => by
      dsimp only
      split_ifs <;> simp only [map_zero]
  have hep : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then ℓ (E₀ (p.1 - p.2) (Ξ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply (ℓ.integrable_comp hEt).congr
    exact Eventually.of_forall fun p => by
      dsimp only
      split_ifs <;> simp only [map_zero]
  have hDuhamel := heatTestedDuhamel ℓ m Q₀ E₀ (fun r w => D (G₀ r w))
    (fun s => Ξ s u) t hφ hq
    (fun r hr => (complexFibreFrozenOriginalConvolutionGraphIntegrand_integrable 𝔛 P A H ED hr.1 (hr.2.le.trans htτ) u).2)
    (fun r hr => complexFibreFrozenOriginalResolvent_convolution_integrable 𝔛 P A H ED hr.1 (hr.2.le.trans htτ) u) hdp hep
    (fun s hs => complexFibreFrozenHeatParametrix_integrated_graph_test
      𝔛 P A H v (Ξ s u) (sub_pos.mpr hs.2))
  have hc := heatTestedVolterraCancellation ℓ m t u (Q₀ t u)
    (∫ s in Ioo 0 t, Q₀ (t - s) (Ξ s u)) dq dw (fun r => E₀ r u) (fun r => Ξ r u) eφ
    hdq hdw hφ heφ
    (complexFibreFrozenHeatParametrix_integrated_graph_test 𝔛 P A H v u ht)
    hDuhamel (fun r hr =>
      sub_eq_iff_eq_add.mp (complexFibreFrozenOriginalResolvent_left_equation 𝔛 P A H ED hr.1 (hr.2.le.trans htτ) u).symm)
  rw [complexFibreFrozenCorrectedOperator_eq_duhamel 𝔛 P A H ED ht htτ u]
  change ℓ (Q₀ t u - ∫ s in Ioo 0 t, Q₀ (t - s) (Ξ s u)) = _
  rw [hc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [complexFibreFrozenCorrectedOriginalDerivative_eq 𝔛 P A H ED hr.1 (hr.2.le.trans htτ) u]
  rfl

theorem complexFibreFrozenCorrectedTrajectory_integrated_smooth_test
    (v : ComplexFibreLineEnergySection 𝔛 P A H) (u : X)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ⟪emb v, (if t = 0 then u else K₀ t u)⟫_ℂ =
      ⟪emb v, u⟫_ℂ - ∫ s in (0 : ℝ)..t, ⟪ds v, dK s u⟫_ℂ := by
  by_cases hzero : t = 0
  · subst t
    simp
  · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    rw [if_neg hzero, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact complexFibreFrozenCorrectedOperator_integrated_smooth_test 𝔛 P A H ED v u hpos ht.2

end ArithCoh.Archimedean.AtlasPort.UHG