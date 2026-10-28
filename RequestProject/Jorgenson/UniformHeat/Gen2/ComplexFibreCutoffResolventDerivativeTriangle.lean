module

public import RequestProject.Archimedean.ComplexFibreCutoffResolventGraphConvolution
public import RequestProject.Archimedean.HeatHalfPowerTriangle
public import RequestProject.Archimedean.ComplexFibreCutoffResolventDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffResolventGraphConvolution

/-! Genuine joint derivative integrability for the selected-cutoff local
Volterra correction. The input gives graph measurability, and the actual
derivative and residual bounds give an integrable Beta triangle. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffResolventTrianglePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)
  (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "Q" => chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val)
  (A.positive j.val) ψ ψ hψ hψ
local notation "Φ" => chartHeatLocalResidualResolvent (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "b" => LD.Cr
local notation "g" => complexFibreCutoffGraphIntegral C σ hSmooth L P A H j ψ ψ

local instance cutoffResolventTriangleComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance cutoffResolventTriangleReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance cutoffResolventTriangleInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance cutoffResolventTriangleOutputReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

include hψsupport in
theorem complexFibreCutoffResolvent_derivative_triangle_aestronglyMeasurable
    {T : ℝ} (hTτ : T ≤ τ) (u : ChartL2) :
    AEStronglyMeasurable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D (g (p.1-p.2) (Φ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  let v : ℝ × ℝ → G := fun p => if p.2 < p.1 then g (p.1-p.2) (Φ p.2 u) else 0
  have hm := positiveStrongAction_triangle_aestronglyMeasurable Q
    (fun w r hr => chartSourceFrozenOperatorTotal_continuousAt (A.weight j.val) (A.smooth j.val)
      (A.positive j.val) ψ ψ hψ hψ w hr)
    (fun s => Φ s u) μ μ
    (chartHeatLocalResidualResolvent_aestronglyMeasurable (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u T hTτ)
  have hJm : AEStronglyMeasurable (fun p => J (v p)) (μ.prod μ) := by
    apply ((R).continuous.comp_aestronglyMeasurable hm).congr
    exact Eventually.of_forall fun p => by
      by_cases hp : p.2 < p.1
      · simp only [if_pos hp, v]
        rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ (sub_pos.mpr hp)]
        exact (complexFibreCutoffGraphIntegral_input C σ hSmooth L P A H j ψ ψ hψ hψ hψsupport
          (sub_pos.mpr hp) (Φ p.2 u)).symm
      · simp only [v, if_neg hp, map_zero]
  have hvm : AEStronglyMeasurable v (μ.prod μ) :=
    (complexFibreIntegratedGraph_aestronglyMeasurable_iff_input C σ hSmooth L P A H (μ.prod μ) v).mpr hJm
  apply ((D).continuous.comp_aestronglyMeasurable hvm).congr
  exact Eventually.of_forall fun p => by
    by_cases hp : p.2 < p.1
    · simp only [v, if_pos hp]
    · simp only [v, if_neg hp, map_zero]

include hψsupport in
theorem complexFibreCutoffResolvent_derivative_triangle_integrable
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : ChartL2) :
    Integrable (fun p : ℝ × ℝ =>
      if p.2 < p.1 then D (g (p.1-p.2) (Φ p.2 u)) else 0)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 T)
  obtain ⟨B,hB,hbound⟩ := exists_complexFibreCutoffGraphIntegral_derivative_bound C σ hSmooth L P A H j ψ ψ hψ
  let N := B*(2*b*‖u‖)
  have hb := LD.Cr_nonneg
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hi : Integrable (fun p : ℝ × ℝ => (Real.sqrt p.2)⁻¹ + heatHalfPowerTriangle p) (μ.prod μ) :=
    ((integrableOn_chartHeatTime_inv_sqrt hT).comp_snd μ).add (integrable_heatHalfPowerTriangle T)
  apply (hi.const_mul N).mono'
    (complexFibreCutoffResolvent_derivative_triangle_aestronglyMeasurable C σ hSmooth L P A H j ψ hψ LD hψsupport hTτ u)
  have hs : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hs] with p hps
  by_cases hp : p.2 < p.1
  · simp only [if_pos hp]
    have hΦ := chartHeatLocalResidualResolvent_apply_norm_le (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD u
      hps.1 (hps.2.le.trans hTτ)
    calc
      _ ≤ B*(1+1/Real.sqrt (p.1-p.2))*‖Φ p.2 u‖ := hbound _ (sub_pos.mpr hp) _
      _ ≤ B*(1+1/Real.sqrt (p.1-p.2))*((2*b*‖u‖)*(Real.sqrt p.2)⁻¹) :=
        mul_le_mul_of_nonneg_left hΦ (by positivity)
      _ = _ := by simp only [N,heatHalfPowerTriangle,if_pos hp,one_div]; ring
  · simp only [if_neg hp,norm_zero]
    exact mul_nonneg hN (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (heatHalfPowerTriangle_nonneg p))

include hψsupport in
theorem complexFibreCutoffResolvent_derivative_convolution_integrableOn
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (u : ChartL2) :
    IntegrableOn (fun r => ∫ s in Ioo 0 r, D (g (r-s) (Φ s u))) (Ioo 0 T) :=
  heatTimeTriangle_integrable_rows (fun r s => D (g (r-s) (Φ s u))) T
    (complexFibreCutoffResolvent_derivative_triangle_integrable C σ hSmooth L P A H j ψ hψ LD hψsupport hT hTτ u)

end ArithCoh.Archimedean.UHG.L