module

public import RequestProject.Archimedean.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Archimedean.HeatHalfPowerTriangle

/-! Joint absolute integrability of the actual original Dolbeault derivative
in the Q0 * (R Φ C) time triangle. Graph measurability is obtained from the
genuine Q0 input. The derivative is dominated by the sum of the one-endpoint
half-power profile and the proved Beta triangle. Fubini then supplies the
time-integrable derivative row integral. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenOriginalDerivativeTrianglePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "Ξ" => complexFibreFrozenOriginalResolvent C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

local instance originalDerivativeTriangleGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance originalDerivativeTriangleGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance originalDerivativeTriangleInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance originalDerivativeTriangleOutputReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreFrozenOriginalResolvent_derivative_triangle_aestronglyMeasurable
    {T : ℝ} (hTτ : T ≤ τ) (u : X) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D
        (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
          (p.1 - p.2) (Ξ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let g : ℝ × ℝ → G := fun p =>
    if p.2 < p.1 then
      complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
        (p.1 - p.2) (Ξ p.2 u) else 0
  have hQm := positiveStrongAction_triangle_aestronglyMeasurable Q₀
    (fun v _ hv => complexFibreFrozenHeatParametrix_continuousAt C σ hSmooth L P A H v hv)
    (fun s => Ξ s u) μ μ
    (complexFibreFrozenOriginalResolvent_aestronglyMeasurable C σ hSmooth L P A H u T hTτ)
  have hJm : AEStronglyMeasurable (fun p => J (g p)) (μ.prod μ) := by
    apply hQm.congr
    exact Eventually.of_forall fun p => by
      by_cases hp : p.2 < p.1
      · simpa only [g, if_pos hp] using
          (complexFibreFrozenHeatParametrixOriginalGraph_input C σ hSmooth L P A H
            (sub_pos.mpr hp) (Ξ p.2 u)).symm
      · simp only [g, if_neg hp, map_zero]
  have hgm : AEStronglyMeasurable g (μ.prod μ) :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input
      C σ hSmooth L P A H (μ.prod μ) g).mpr hJm
  have hDm := (D).continuous.comp_aestronglyMeasurable hgm
  apply hDm.congr
  exact Eventually.of_forall fun p => by
    by_cases hp : p.2 < p.1
    · simp only [g, if_pos hp]
    · simp only [g, if_neg hp, map_zero]

theorem complexFibreFrozenOriginalResolvent_derivative_triangle_integrable
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : X) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D
        (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
          (p.1 - p.2) (Ξ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨B, hB, hb⟩ :=
    exists_complexFibreFrozenOriginalConvolutionGraphIntegrand_derivative_bound
      C σ hSmooth L P A H
  let N := B * complexFibreFrozenOriginalForcingBound C σ hSmooth L P A H * ‖u‖
  have hN : 0 ≤ N := mul_nonneg
    (mul_nonneg hB.le (complexFibreFrozenOriginalForcingBound_nonneg C σ hSmooth L P A H))
    (norm_nonneg u)
  have hm : Integrable (fun p : ℝ × ℝ =>
      (Real.sqrt p.2)⁻¹ + heatHalfPowerTriangle p) (μ.prod μ) :=
    ((integrableOn_chartHeatTime_inv_sqrt hT).comp_snd μ).add
      (integrable_heatHalfPowerTriangle T)
  apply (hm.const_mul N).mono'
    (complexFibreFrozenOriginalResolvent_derivative_triangle_aestronglyMeasurable
      C σ hSmooth L P A H hTτ u)
  have hr : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hs : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hr, hs] with p hpr hps
  by_cases hp : p.2 < p.1
  · simp only [if_pos hp]
    calc
      _ ≤ N * ((1 + (Real.sqrt (p.1 - p.2))⁻¹) * (Real.sqrt p.2)⁻¹) := by
        exact hb p.1 (hpr.2.le.trans hTτ) u p.2 ⟨hps.1, hp⟩
      _ = _ := by simp only [heatHalfPowerTriangle, if_pos hp]; ring
  · simp only [if_neg hp, norm_zero]
    exact mul_nonneg hN (add_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (heatHalfPowerTriangle_nonneg p))

theorem complexFibreFrozenOriginalResolvent_derivative_convolution_integrableOn
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : X) :
    IntegrableOn (fun r => ∫ s in Ioo 0 r, D
      (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
        (r - s) (Ξ s u))) (Ioo 0 T) :=
  heatTimeTriangle_integrable_rows
    (fun r s => D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
      (r - s) (Ξ s u))) T
    (complexFibreFrozenOriginalResolvent_derivative_triangle_integrable
      C σ hSmooth L P A H hT hTτ u)

theorem complexFibreFrozenOriginalResolvent_derivative_triangle_integral_swap
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : X) :
    (∫ s in Ioo 0 T, ∫ r in Ioo s T, D
      (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
        (r - s) (Ξ s u))) =
      ∫ r in Ioo 0 T, ∫ s in Ioo 0 r, D
        (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
          (r - s) (Ξ s u)) :=
  heatTimeTriangle_integral_swap
    (fun r s => D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H
      (r - s) (Ξ s u))) T
    (complexFibreFrozenOriginalResolvent_derivative_triangle_integrable
      C σ hSmooth L P A H hT hTτ u)

end ArithCoh.Archimedean

