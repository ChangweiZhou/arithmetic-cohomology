module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatForcingTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedOriginalWeakEquation
public import RequestProject.Archimedean.HeatTestedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatForcingEquation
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
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingTriangle

/-! The integrated inhomogeneous equation for the actual original heat
convolved with an arbitrary measurable half-power forcing. Absolute graph
and derivative triangle integrability are proved by the preceding modules. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "CG" => complexFibreFrozenCorrectedOriginalGraph 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

local instance heatForcingEquationComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance heatForcingEquationReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance heatForcingEquationInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance heatForcingEquationDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y



local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A

theorem complexFibreIntegratedHeatForcing_integrated_smooth_test
    (v : ComplexFibreLineEnergySection 𝔛 P A H)
    (g : ℝ → X) {N t : ℝ} (hN : 0 ≤ N) (ht : 0 < t) (htτ : t ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hbound : ∀ s ∈ Ioo 0 t, ‖g s‖ ≤ N/Real.sqrt s) :
    ⟪emb v, ∫ s in Ioo 0 t, Heat (t-s) (g s)⟫_ℂ =
      (∫ s in Ioo 0 t, ⟪emb v,g s⟫_ℂ) -
        ∫ r in Ioo 0 t, ⟪ds v,∫ s in Ioo 0 r, D (CG (r-s) (g s))⟫_ℂ := by
  let ℓ := innerSL ℂ (emb v)
  let m := innerSL ℂ (ds v)
  have hu : IntegrableOn g (Ioo 0 t) := by
    apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul N).mono' hg
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      simpa only [div_eq_mul_inv] using hbound s hs
  have hq : IntegrableOn (fun s => Heat (t-s) (g s)) (Ioo 0 t) := by
    have hF := (complexFibreIntegratedHeatForcingGraphIntegrand_integrable
      𝔛 P A H ED g hN ht htτ hg hbound).1
    apply ((J).integrable_comp hF).congr
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      complexFibreIntegratedHeatForcingGraphIntegrand_input 𝔛 P A H ED g htτ hs
  have hd : ∀ r ∈ Ioo 0 t, IntegrableOn (fun s => D (CG (r-s) (g s))) (Ioo 0 r) := by
    intro r hr
    have hs : Ioo 0 r ⊆ Ioo 0 t := fun _ h => ⟨h.1,h.2.trans hr.2⟩
    exact (complexFibreIntegratedHeatForcingGraphIntegrand_integrable
      𝔛 P A H ED g hN hr.1 (hr.2.le.trans htτ)
      (hg.mono_measure (Measure.restrict_mono hs le_rfl)) (fun s h => hbound s (hs h))).2
  have hdp : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then m (D (CG (p.1-p.2) (g p.2))) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply (m.integrable_comp (complexFibreIntegratedHeatForcing_derivative_triangle_integrable
      𝔛 P A H ED g hN ht htτ hg hbound)).congr
    exact Eventually.of_forall fun p => by
      dsimp only
      split_ifs <;> simp only [map_zero]
  have he : ∀ s ∈ Ioo 0 t,
      ℓ (Heat (t-s) (g s)) = ℓ (g s) +
        ∫ a in Ioo 0 (t-s), -m (D (CG a (g s))) + ℓ ((0 : X →L[ℂ] X) (g s)) := by
    intro s hs
    have hpos : 0 < t-s := sub_pos.mpr hs.2
    have hτ : t-s ≤ τ := (sub_le_self t hs.1.le).trans htτ
    have h := complexFibreFrozenCorrectedOperator_integrated_smooth_test
      𝔛 P A H ED v (g s) hpos hτ
    rw [complexFibreFrozenCorrectedOperator_eq_integratedHeat 𝔛 P A H ED hpos hτ] at h
    change ℓ (Heat (t-s) (g s)) = ℓ (g s) - ∫ a in Ioo 0 (t-s), m (D (CG a (g s))) at h
    simpa only [ContinuousLinearMap.zero_apply,map_zero,add_zero,integral_neg,sub_eq_add_neg] using h
  have h := heatTestedDuhamel ℓ m Heat (fun _ => (0 : X →L[ℂ] X))
    (fun r w => D (CG r w)) g t hu hq hd
    (fun _ _ => by simpa only [ContinuousLinearMap.zero_apply] using
      (integrable_zero ℝ X _))
    hdp (by simpa only [ContinuousLinearMap.zero_apply,map_zero,ite_self] using
      (integrable_zero (ℝ × ℝ) ℂ _)) he
  simpa only [ContinuousLinearMap.zero_apply,integral_zero,map_zero,add_zero,
    integral_neg,sub_eq_add_neg] using h

end ArithCoh.Archimedean.AtlasPort.UHG.L