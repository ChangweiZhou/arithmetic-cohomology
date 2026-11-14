module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator

/-! The existing corrected family has an actual original graph witness.
The witness is the Q0 graph minus the literal convolution graph. Its
derivative has an ordinary integrable half-power bound at zero. All domain
statements are on positive times; the value of a continuous trajectory at
zero is to be supplied by the original initial vector. Fresh Lean required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenCorrectedDomainPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "K₀" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "N" => complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H ED

local instance correctedOriginalGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance correctedOriginalGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance correctedOriginalInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance correctedOriginalDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreFrozenCorrectedOriginalGraph (t : ℝ) (u : X) : G :=
  complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u -
    ∫ s in Ioo 0 t, complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s

def complexFibreFrozenCorrectedOriginalDerivative (t : ℝ) (u : X) : Y :=
  D (complexFibreFrozenCorrectedOriginalGraph C σ hSmooth L P A H ED t u)

theorem complexFibreFrozenCorrectedOriginalGraph_input
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : X) :
    J (complexFibreFrozenCorrectedOriginalGraph C σ hSmooth L P A H ED t u) = K₀ t u := by
  rw [complexFibreFrozenCorrectedOriginalGraph, map_sub,
    complexFibreFrozenHeatParametrixOriginalGraph_input C σ hSmooth L P A H ht u,
    complexFibreIntegratedGraph_integral_input C σ hSmooth L P A H (volume.restrict (Ioo 0 t)) _
      (complexFibreFrozenOriginalConvolutionGraphIntegrand_integrable C σ hSmooth L P A H ED ht htτ u).1,
    complexFibreFrozenOriginalConvolution_input_integral C σ hSmooth L P A H ED t u]
  exact (complexFibreFrozenCorrectedOperator_eq_duhamel C σ hSmooth L P A H ED ht htτ u).symm

theorem complexFibreFrozenCorrected_mem_originalGraph
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : X) :
    (K₀ t u, complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED t u) ∈ (T).graph := by
  rw [← complexFibreFrozenCorrectedOriginalGraph_input C σ hSmooth L P A H ED ht htτ u,
    complexFibreIntegratedDbarOperator_graph]
  exact (complexFibreFrozenCorrectedOriginalGraph C σ hSmooth L P A H ED t u).property

theorem complexFibreFrozenCorrectedOriginalDerivative_eq
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : X) :
    complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED t u =
      D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u) -
        ∫ s in Ioo 0 t, D (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s) := by
  rw [complexFibreFrozenCorrectedOriginalDerivative, complexFibreFrozenCorrectedOriginalGraph,
    map_sub, complexFibreIntegratedGraph_integral_derivative C σ hSmooth L P A H
      (volume.restrict (Ioo 0 t)) _
      (complexFibreFrozenOriginalConvolutionGraphIntegrand_integrable C σ hSmooth L P A H ED ht htτ u).1]

theorem exists_complexFibreFrozenCorrectedOriginalDerivative_bound :
    ∃ B > 0, ∀ t (ht : 0 < t) (htτ : t ≤ τ) (u : X),
      ‖complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED t u‖ ≤
        B * (1 + (Real.sqrt t)⁻¹) * ‖u‖ := by
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound
    C σ hSmooth L P A H
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_complexFibreFrozenOriginalConvolution_derivative_bound C σ hSmooth L P A H ED
  have hN : 0 ≤ N := complexFibreFrozenOriginalForcingBound_nonneg C σ hSmooth L P A H ED
  let c := B₁ * N * (2 * Real.sqrt τ + Real.pi)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨B₀ + c, add_pos_of_pos_of_nonneg hB₀ hc, ?_⟩
  intro t ht htτ u
  have hi : 0 ≤ (Real.sqrt t)⁻¹ := by positivity
  have hn : 0 ≤ ‖u‖ := norm_nonneg _
  rw [complexFibreFrozenCorrectedOriginalDerivative_eq C σ hSmooth L P A H ED ht htτ u]
  calc
    _ ≤ ‖D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u)‖ +
        ‖∫ s in Ioo 0 t, D (complexFibreFrozenOriginalConvolutionGraphIntegrand C σ hSmooth L P A H ED t u s)‖ :=
      norm_sub_le _ _
    _ ≤ B₀ * (1 + (Real.sqrt t)⁻¹) * ‖u‖ +
        (B₁ * N * ‖u‖) * (2 * Real.sqrt t + Real.pi) := by
      simpa only [one_div] using add_le_add (hb₀ t ht u) (hb₁ t ht htτ u)
    _ ≤ B₀ * (1 + (Real.sqrt t)⁻¹) * ‖u‖ + c * ‖u‖ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (B₁ * N * ‖u‖) * (2 * Real.sqrt τ + Real.pi) :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_le_sqrt htτ]) (by positivity)
        _ = _ := by dsimp [c]; ring
    _ ≤ _ := by nlinarith [mul_nonneg hc (mul_nonneg hi hn)]

theorem complexFibreFrozenCorrectedOriginalDerivative_aestronglyMeasurable
    (u : X) (r : ℝ) (hrτ : r ≤ τ) :
    AEStronglyMeasurable (fun t => complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED t u)
      (volume.restrict (Ioo 0 r)) := by
  have hm : AEStronglyMeasurable (fun t => K₀ t u) (volume.restrict (Ioo 0 r)) :=
    ((complexFibreFrozenCorrectedOperator_continuousOn C σ hSmooth L P A H ED u).mono
      (fun _ ht => ⟨ht.1, ht.2.le.trans hrτ⟩)).aestronglyMeasurable measurableSet_Ioo
  have hJm : AEStronglyMeasurable
      (fun t => J (complexFibreFrozenCorrectedOriginalGraph C σ hSmooth L P A H ED t u))
      (volume.restrict (Ioo 0 r)) := by
    apply hm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (complexFibreFrozenCorrectedOriginalGraph_input C σ hSmooth L P A H ED
      ht.1 (ht.2.le.trans hrτ) u).symm
  exact (D).continuous.comp_aestronglyMeasurable
    ((complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H
      (volume.restrict (Ioo 0 r)) _).mpr hJm)

theorem complexFibreFrozenCorrectedOriginalDerivative_integrableOn
    (u : X) {r : ℝ} (hr : 0 < r) (hrτ : r ≤ τ) :
    IntegrableOn (fun t => complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED t u)
      (Ioo 0 r) := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenCorrectedOriginalDerivative_bound C σ hSmooth L P A H ED
  have hmajorant : IntegrableOn (fun t : ℝ => (B * ‖u‖) * (1 + (Real.sqrt t)⁻¹)) (Ioo 0 r) :=
    ((integrable_const (1 : ℝ)).add (integrableOn_chartHeatTime_inv_sqrt hr)).const_mul _
  apply hmajorant.mono'
    (complexFibreFrozenCorrectedOriginalDerivative_aestronglyMeasurable C σ hSmooth L P A H ED u r hrτ)
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
    convert hb t ht.1 (ht.2.le.trans hrτ) u using 1 <;> ring

theorem complexFibreFrozenCorrectedOriginalDerivative_intervalIntegrable
    (u : X) {r : ℝ} (hr : 0 ≤ r) (hrτ : r ≤ τ) :
    IntervalIntegrable
      (fun t => complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED t u) volume 0 r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    exact IntervalIntegrable.refl
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).2
      (complexFibreFrozenCorrectedOriginalDerivative_integrableOn C σ hSmooth L P A H ED u hp hrτ)

end ArithCoh.Archimedean.UHG