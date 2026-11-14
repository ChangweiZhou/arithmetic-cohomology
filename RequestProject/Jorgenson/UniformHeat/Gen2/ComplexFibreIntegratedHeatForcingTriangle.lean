module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatForcingDomain
public import RequestProject.Archimedean.HeatHalfPowerTriangle
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatForcingTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingDomain

/-! Absolute derivative Fubini for time-dependent half-power forcing under
 the actual heat on the original Hilbert carrier. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance heatForcingTrianglePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "CG" => complexFibreFrozenCorrectedOriginalGraph C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

local instance heatForcingTriangleComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance heatForcingTriangleReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance heatForcingTriangleInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance heatForcingTriangleDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y


theorem complexFibreIntegratedHeatForcing_derivative_triangle_aestronglyMeasurable
    (g : ℝ → X) {T : ℝ} (hTτ : T ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D (CG (p.1-p.2) (g p.2)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let v : ℝ × ℝ → G := fun p => if p.2 < p.1 then CG (p.1-p.2) (g p.2) else 0
  have hm := positiveStrongAction_triangle_aestronglyMeasurable Heat
    (fun u _ _ => (complexFibreIntegratedHeatReal_continuous C σ hSmooth L P A H u).continuousAt)
    g μ μ hg
  have hr : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hs : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hJm : AEStronglyMeasurable (fun p => J (v p)) (μ.prod μ) := by
    apply hm.congr
    filter_upwards [hr,hs] with p hpr hps
    by_cases hp : p.2 < p.1
    · simp only [v,if_pos hp]
      exact (complexFibreIntegratedHeatForcingGraphIntegrand_input C σ hSmooth L P A H ED
        g (hpr.2.le.trans hTτ) ⟨hps.1,hp⟩).symm
    · simp only [v,if_neg hp,map_zero]
  have hvm : AEStronglyMeasurable v (μ.prod μ) :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H
      (μ.prod μ) v).mpr hJm
  apply ((D).continuous.comp_aestronglyMeasurable hvm).congr
  exact Eventually.of_forall fun p => by
    by_cases hp : p.2 < p.1
    · simp only [v,if_pos hp]
    · simp only [v,if_neg hp,map_zero]

theorem complexFibreIntegratedHeatForcing_derivative_triangle_integrable
    (g : ℝ → X) {N T : ℝ} (hN : 0 ≤ N) (hT : 0 < T) (hTτ : T ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hbound : ∀ s ∈ Ioo 0 T, ‖g s‖ ≤ N/Real.sqrt s) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D (CG (p.1-p.2) (g p.2)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨B,hB,hder⟩ := exists_complexFibreFrozenCorrectedOriginalDerivative_bound C σ hSmooth L P A H ED
  have hi : Integrable (fun p : ℝ × ℝ =>
      (Real.sqrt p.2)⁻¹ + heatHalfPowerTriangle p) (μ.prod μ) :=
    ((integrableOn_chartHeatTime_inv_sqrt hT).comp_snd μ).add (integrable_heatHalfPowerTriangle T)
  apply (hi.const_mul (B*N)).mono'
    (complexFibreIntegratedHeatForcing_derivative_triangle_aestronglyMeasurable
      C σ hSmooth L P A H ED g hTτ hg)
  have hr : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hs : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hr,hs] with p hpr hps
  by_cases hp : p.2 < p.1
  · simp only [if_pos hp]
    have htsτ : p.1-p.2 ≤ τ := (sub_le_self p.1 hps.1.le).trans (hpr.2.le.trans hTτ)
    calc
      _ ≤ B*(1+(Real.sqrt (p.1-p.2))⁻¹)*‖g p.2‖ := hder _ (sub_pos.mpr hp) htsτ _
      _ ≤ B*(1+(Real.sqrt (p.1-p.2))⁻¹)*(N/Real.sqrt p.2) :=
        mul_le_mul_of_nonneg_left (hbound p.2 hps) (by positivity)
      _ = _ := by simp only [heatHalfPowerTriangle,if_pos hp,div_eq_mul_inv]; ring
  · simp only [if_neg hp,norm_zero]
    exact mul_nonneg (mul_nonneg hB.le hN)
      (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (heatHalfPowerTriangle_nonneg p))

theorem complexFibreIntegratedHeatForcing_derivative_convolution_integrableOn
    (g : ℝ → X) {N T : ℝ} (hN : 0 ≤ N) (hT : 0 < T) (hTτ : T ≤ τ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hbound : ∀ s ∈ Ioo 0 T, ‖g s‖ ≤ N/Real.sqrt s) :
    IntegrableOn (fun r => ∫ s in Ioo 0 r, D (CG (r-s) (g s))) (Ioo 0 T) :=
  heatTimeTriangle_integrable_rows (fun r s => D (CG (r-s) (g s))) T
    (complexFibreIntegratedHeatForcing_derivative_triangle_integrable
      C σ hSmooth L P A H ED g hN hT hTτ hg hbound)

end ArithCoh.Archimedean.UHG.L