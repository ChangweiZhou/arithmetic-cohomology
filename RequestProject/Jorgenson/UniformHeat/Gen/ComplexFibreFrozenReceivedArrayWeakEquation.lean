module

public import RequestProject.Archimedean.ComplexFibreFrozenReceivedArrayEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDerivativeTriangle
public import RequestProject.Archimedean.ComplexFibreFrozenOriginalIntegratedEquation
public import RequestProject.Archimedean.HeatTestedVolterraCancellation
public import RequestProject.Archimedean.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator

/-! The actual corrected received array has an original graph witness and
satisfies the integrated weak heat equation on arbitrary array inputs.
The initial value remains R M u. The residual cancels by the proved array
left resolvent identity after receiving; all time and triangle integrability
comes from the literal constructed families. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedArrayWeakEquationPointTopology :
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
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "E₀" => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H
local notation "G₀" => complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
local notation "GQ" => complexFibreFrozenReceivedArrayGraph C σ hSmooth L P A H
local notation "g" => complexFibreFrozenReceivedArrayConvolutionGraphIntegrand C σ hSmooth L P A H ED
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "ds" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

local instance receivedArrayWeakGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance receivedArrayWeakGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance receivedArrayWeakInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance receivedArrayWeakDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

def complexFibreFrozenCorrectedReceivedArrayGraph (t : ℝ) (u : P.frames → ChartL2) : G :=
  GQ t u - ∫ s in Ioo 0 t, g t u s

local notation "GK" => complexFibreFrozenCorrectedReceivedArrayGraph C σ hSmooth L P A H ED

theorem complexFibreFrozenCorrectedReceivedArrayGraph_input
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    J (GK t u) = R (Q t u - Correction t u) := by
  have hi := (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_integrable C σ hSmooth L P A H ED ht htτ u).1
  rw [complexFibreFrozenCorrectedReceivedArrayGraph, map_sub,
    complexFibreFrozenReceivedArrayGraph_input C σ hSmooth L P A H ht u,
    ← (J).integral_comp_comm hi,
    complexFibreFrozenReceivedArrayConvolution_input_integral,
    complexFibreFrozenReceivedArray_eq_duhamel C σ hSmooth L P A H ED ht htτ u]

theorem complexFibreFrozenCorrectedReceivedArrayGraph_derivative
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    D (GK t u) = D (GQ t u) - ∫ s in Ioo 0 t, D (G₀ (t - s) (R (Φ s u))) := by
  have hi := (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_integrable C σ hSmooth L P A H ED ht htτ u).1
  rw [complexFibreFrozenCorrectedReceivedArrayGraph, map_sub, ← (D).integral_comp_comm hi]
  rfl

theorem complexFibreFrozenCorrectedReceivedArray_mem_originalGraph
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    (R (Q t u - Correction t u), D (GK t u)) ∈ (T).graph := by
  rw [← complexFibreFrozenCorrectedReceivedArrayGraph_input C σ hSmooth L P A H ED ht htτ u,
    complexFibreIntegratedDbarOperator_graph]
  exact (GK t u).property

theorem complexFibreFrozenCorrectedReceivedArrayGraph_derivative_integrableOn
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun r => D (GK r u)) (Ioo 0 t) := by
  apply ((complexFibreFrozenReceivedArrayGraph_derivative_integrableOn C σ hSmooth L P A H u ht).sub
    (complexFibreFrozenReceivedArrayResolvent_derivative_convolution_integrableOn C σ hSmooth L P A H ED ht htτ u)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (complexFibreFrozenCorrectedReceivedArrayGraph_derivative C σ hSmooth L P A H ED hr.1 (hr.2.le.trans htτ) u).symm

theorem complexFibreFrozenCorrectedReceivedArray_integrated_smooth_test
    (v : ComplexFibreLineEnergySection C σ hSmooth L P A H) (u : P.frames → ChartL2)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ⟪emb v, R (Q t u - Correction t u)⟫_ℂ =
      ⟪emb v, R (M u)⟫_ℂ - ∫ s in Ioo 0 t, ⟪ds v, D (GK s u)⟫_ℂ := by
  let ℓ := innerSL ℂ (emb v)
  let m := innerSL ℂ (ds v)
  let dq := fun r => D (GQ r u)
  let dw := fun r => ∫ s in Ioo 0 r, D (G₀ (r - s) (R (Φ s u)))
  let eφ := fun r => ∫ s in Ioo 0 r, E₀ (r - s) (R (Φ s u))
  have hdq : IntegrableOn dq (Ioo 0 t) :=
    complexFibreFrozenReceivedArrayGraph_derivative_integrableOn C σ hSmooth L P A H u ht
  have hdw : IntegrableOn dw (Ioo 0 t) :=
    complexFibreFrozenReceivedArrayResolvent_derivative_convolution_integrableOn C σ hSmooth L P A H ED ht htτ u
  have hφ := complexFibreFrozenReceivedArrayResolvent_integrableOn C σ hSmooth L P A H ED u ht htτ
  have hq := complexFibreFrozenReceivedArrayResolvent_heat_convolution_integrable C σ hSmooth L P A H ED ht htτ u
  have hEt := complexFibreFrozenReceivedArrayResolvent_triangle_integrable C σ hSmooth L P A H ED htτ u
  have heφ : IntegrableOn eφ (Ioo 0 t) :=
    heatTimeTriangle_integrable_rows (fun r s => E₀ (r - s) (R (Φ s u))) t hEt
  have hdp : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then m (D (G₀ (p.1 - p.2) (R (Φ p.2 u)))) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply (m.integrable_comp
      (complexFibreFrozenReceivedArrayResolvent_derivative_triangle_integrable C σ hSmooth L P A H ED ht htτ u)).congr
    exact Eventually.of_forall fun p => by
      dsimp only
      split_ifs <;> simp only [map_zero]
  have hep : Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then ℓ (E₀ (p.1 - p.2) (R (Φ p.2 u))) else 0)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    apply (ℓ.integrable_comp hEt).congr
    exact Eventually.of_forall fun p => by
      dsimp only
      split_ifs <;> simp only [map_zero]
  have hDuhamel := heatTestedDuhamel ℓ m Q₀ E₀ (fun r w => D (G₀ r w))
    (fun s => R (Φ s u)) t hφ hq
    (fun r hr => (complexFibreFrozenReceivedArrayConvolutionGraphIntegrand_integrable C σ hSmooth L P A H ED hr.1 (hr.2.le.trans htτ) u).2)
    (fun r hr => complexFibreFrozenReceivedArrayResolvent_residual_convolution_integrable C σ hSmooth L P A H ED hr.1 (hr.2.le.trans htτ) u) hdp hep
    (fun s hs => complexFibreFrozenHeatParametrix_integrated_graph_test
      C σ hSmooth L P A H v (R (Φ s u)) (sub_pos.mpr hs.2))
  have hc := heatTestedVolterraCancellation ℓ m t (R (M u)) (R (Q t u))
    (∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u))) dq dw (fun r => R (E r u)) (fun r => R (Φ r u)) eφ
    hdq hdw hφ heφ
    (complexFibreFrozenReceivedArray_integrated_test C σ hSmooth L P A H v u ht)
    hDuhamel (fun r hr =>
      sub_eq_iff_eq_add.mp (complexFibreFrozenReceivedArrayResolvent_left_equation C σ hSmooth L P A H ED hr.1 (hr.2.le.trans htτ) u).symm)
  rw [complexFibreFrozenReceivedArray_eq_duhamel C σ hSmooth L P A H ED ht htτ u]
  change ℓ (R (Q t u) - ∫ s in Ioo 0 t, Q₀ (t - s) (R (Φ s u))) = _
  rw [hc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [complexFibreFrozenCorrectedReceivedArrayGraph_derivative C σ hSmooth L P A H ED hr.1 (hr.2.le.trans htτ) u]
  rfl

end ArithCoh.Archimedean.UHG