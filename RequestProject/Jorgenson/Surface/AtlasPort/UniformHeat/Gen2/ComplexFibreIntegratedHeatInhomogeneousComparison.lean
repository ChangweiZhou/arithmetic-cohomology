module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatGraphTestUniqueness
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatForcingEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatInhomogeneousComparison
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
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingTriangle

/-! The actual inhomogeneous original-graph equation determines its Duhamel
solution. Subtract the constructed heat-forcing graph, whose derivative is
time-integrable by absolute triangle integrability, and apply homogeneous
smooth-test uniqueness. The candidate needs no separate continuity premise. -/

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
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "CG" => complexFibreFrozenCorrectedOriginalGraph 𝔛 P A H ED
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "emb" => complexFibreLineL2Embedding 𝔛 P A H
local notation "ds" => complexFibreLineL2SmoothDbar 𝔛 P H A

local instance inhomogeneousHeatComparisonInputReal : NormedSpace ℝ X :=
  NormedSpace.restrictScalars ℝ ℂ X
local instance inhomogeneousHeatComparisonDerivativeReal : NormedSpace ℝ Y :=
  NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreIntegratedHeatReal_eq_duhamel_of_integrable_graph_tests
    (u : ℝ → X) (d : ℝ → Y) (g : ℝ → X)
    {N T₀ : ℝ} (hN : 0 ≤ N) (hT : 0 < T₀) (hTτ : T₀ ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 T₀)))
    (hbound : ∀ s ∈ Ioo 0 T₀, ‖g s‖ ≤ N / Real.sqrt s)
    (hgraph : ∀ s ∈ Ioc 0 T₀, (u s, d s) ∈ (T).graph)
    (hd : IntegrableOn d (Ioo 0 T₀))
    (heq : ∀ r ∈ Ioc 0 T₀,
      ∀ v : ComplexFibreLineEnergySection 𝔛 P A H,
        ⟪emb v, u r⟫_ℂ = ⟪emb v, u 0⟫_ℂ +
          ∫ s in Ioo 0 r, ⟪emb v, g s⟫_ℂ - ⟪ds v, d s⟫_ℂ)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    u t = Heat t (u 0) + ∫ s in Ioo 0 t, Heat (t - s) (g s) := by
  let V : ℝ → X := fun r => ∫ s in Ioo 0 r, Heat (r - s) (g s)
  let Z : ℝ → Y := fun r => ∫ s in Ioo 0 r, D (CG (r - s) (g s))
  let w : ℝ → X := fun r => u r - V r
  let k : ℝ → Y := fun r => d r - Z r
  have hV0 : V 0 = 0 := by simp only [V, Ioo_self, Measure.restrict_empty, integral_zero_measure]
  have hw0 : w 0 = u 0 := by simp only [w, hV0, sub_zero]
  have hsub {r : ℝ} (hr : r ≤ T₀) : Ioo 0 r ⊆ Ioo 0 T₀ :=
    fun _ hs => ⟨hs.1, hs.2.trans_le hr⟩
  have hgm {r : ℝ} (hr : r ≤ T₀) :
      AEStronglyMeasurable g (volume.restrict (Ioo 0 r)) :=
    hg.mono_measure (Measure.restrict_mono (hsub hr) le_rfl)
  have hgi : IntegrableOn g (Ioo 0 T₀) := by
    apply ((integrableOn_chartHeatTime_inv_sqrt hT).const_mul N).mono' hg
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      simpa only [div_eq_mul_inv] using hbound s hs
  have hZi : IntegrableOn Z (Ioo 0 T₀) :=
    complexFibreIntegratedHeatForcing_derivative_convolution_integrableOn
      𝔛 P A H ED g hN hT hTτ hg hbound
  have hVgraph (r : ℝ) (hr : r ∈ Ioc 0 T₀) : (V r, Z r) ∈ (T).graph := by
    obtain ⟨hv, hder⟩ := complexFibreIntegratedHeatForcing_integral_mem_dbarDomain
      𝔛 P A H ED g hN hr.1 (hr.2.trans hTτ) (hgm hr.2)
      (fun s hs => hbound s (hsub hr.2 hs))
    have hm := (T).mem_graph ⟨V r, hv⟩
    change (V r, T ⟨V r, hv⟩) ∈ (T).graph at hm
    change T ⟨V r, hv⟩ = Z r at hder
    rw [hder] at hm
    exact hm
  have hwgraph : ∀ r ∈ Ioc 0 T₀, (w r, k r) ∈ (T).graph := by
    intro r hr
    exact (T).graph.sub_mem (hgraph r hr) (hVgraph r hr)
  have hki : ∀ r ∈ Icc 0 T₀, IntervalIntegrable k volume 0 r := by
    intro r hr
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).2
      ((hd.mono_set (hsub hr.2)).sub (hZi.mono_set (hsub hr.2)))
  have hweq : ∀ r ∈ Icc 0 T₀,
      ∀ v : ComplexFibreLineEnergySection 𝔛 P A H,
        ⟪emb v, w r⟫_ℂ = ⟪emb v, w 0⟫_ℂ -
          ∫ s in 0..r, ⟪ds v, k s⟫_ℂ := by
    intro r hr v
    by_cases hr0 : r = 0
    · subst r
      simp only [intervalIntegral.integral_same, sub_zero]
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    let ℓ : X →L[ℂ] ℂ := innerSL ℂ (emb v)
    let m : Y →L[ℂ] ℂ := innerSL ℂ (ds v)
    have hu : ℓ (u r) = ℓ (u 0) + ∫ s in Ioo 0 r, ℓ (g s) - m (d s) :=
      heq r ⟨hrpos, hr.2⟩ v
    have hV : ℓ (V r) = (∫ s in Ioo 0 r, ℓ (g s)) -
        ∫ s in Ioo 0 r, m (Z s) :=
      complexFibreIntegratedHeatForcing_integrated_smooth_test
        𝔛 P A H ED v g hN hrpos (hr.2.trans hTτ) (hgm hr.2)
        (fun s hs => hbound s (hsub hr.2 hs))
    have hig : IntegrableOn (fun s => ℓ (g s)) (Ioo 0 r) :=
      ℓ.integrable_comp (hgi.mono_set (hsub hr.2))
    have hid : IntegrableOn (fun s => m (d s)) (Ioo 0 r) :=
      m.integrable_comp (hd.mono_set (hsub hr.2))
    have hiZ : IntegrableOn (fun s => m (Z s)) (Ioo 0 r) :=
      m.integrable_comp (hZi.mono_set (hsub hr.2))
    change ℓ (u r - V r) = ℓ (w 0) - ∫ s in 0..r, m (d s - Z s)
    rw [hw0, map_sub, hu, hV, intervalIntegral.integral_of_le hr.1,
      integral_Ioc_eq_integral_Ioo]
    simp only [map_sub]
    rw [integral_sub hig hid, integral_sub hid hiZ]
    ring
  have hheat := complexFibreIntegratedHeatReal_unique_of_integrable_graph_tests
    𝔛 P A H w k hwgraph hki hweq ht
  rw [hw0] at hheat
  exact sub_eq_iff_eq_add.mp hheat

end ArithCoh.Archimedean.AtlasPort.UHG.L