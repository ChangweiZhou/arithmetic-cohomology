module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectMeasurable
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectConvolutionIntegrability
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedForcingBound
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedKernelUniformMass
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectForcingBound
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreReceivedLocalDefectMeasurable

/-! Absolute time integrability of the literal scalar heat/defect spatial
convolution. The constructed constant N is retained. Joint measurability
comes from positive-window totalizations, and the actual row mass reduces
the spatial integral to the integrable profile M*N/sqrt(s). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedDefectIntegrabilityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance receivedDefectIntegrabilityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance receivedDefectIntegrabilityIndexTopology : TopologicalSpace P.frames := ⊥
local instance receivedDefectIntegrabilityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "Z" => P.frames × ℂ
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τglobal" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "M" => complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H ED

theorem measurable_complexFibreCorrectedCountedKernel_positiveWindow :
    Measurable (fun p : ℝ × Z × Z =>
      if p.1 ∈ Ioc 0 τglobal then Hcorr p.1 p.2.1 p.2.2 else 0) := by
  classical
  have hc : ContinuousOn (fun p : ℝ × Z × Z => Hcorr p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Ioc 0 τglobal} := by
    intro p hp
    have hh := complexFibreFrozenCorrectedCountedKernel_stripContinuous C σ hSmooth L P A H ED
      (p.1 / 2) (half_pos hp.1) p ⟨(half_lt_self hp.1).le, hp.2⟩
    apply hh.mono_of_mem_nhdsWithin
    have hlo : ∀ᶠ q : ℝ × Z × Z in 𝓝 p, p.1 / 2 < q.1 :=
      continuous_fst.continuousAt (Ioi_mem_nhds (half_lt_self hp.1))
    filter_upwards [nhdsWithin_le_nhds hlo, self_mem_nhdsWithin] with q hq hqI
    exact ⟨hq.le, hqI.2⟩
  simpa only [Set.piecewise, Set.mem_setOf_eq] using hc.measurable_piecewise
    (continuous_const (y := (0 : ℂ))).continuousOn
    (measurableSet_Ioc.preimage measurable_fst)

variable (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)
  (β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))

local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Kdef" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ
local notation "Fc" => complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ LD β

theorem exists_complexFibreReceivedLocalDefect_convolution_integrable
    (hβ : ∀ y, ‖β y‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ N ≥ 0, ∀ t > 0, t ≤ τ → t ≤ τlocal → t ≤ τglobal →
      ∀ (x : Z) (y : ℂ),
        IntegrableOn (fun s => ∫ z,
          Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ) (Ioo 0 t) ∧
        (∀ s ∈ Ioo 0 t,
          ‖∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ‖ ≤ M * N / Real.sqrt s) := by
  classical
  obtain ⟨τ, hτ, hτ1, N, hN, hdef⟩ :=
    exists_complexFibreReceivedLocalDefectKernel_halfPower_bound C σ hSmooth L P A H j ψ hψ hd
  refine ⟨τ, hτ, hτ1, N, hN, ?_⟩
  intro t ht htτ htlocal htglobal x y
  have htime (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 τglobal :=
    ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans htglobal⟩
  have hraw (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Z) :
      ‖Kdef s z y * (β y : ℂ)‖ ≤ N / Real.sqrt s := by
    by_cases hy : y ∈ tsupport β
    · have hβc : ‖(β y : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real] using hβ y
      exact (complexFibreReceivedLocalDefectKernel_mul_source_norm_le
        C σ hSmooth L P A H j ψ s z y (β y : ℂ) hβc).trans
        (hdef y (hflat y hy) s hs.1 (hs.2.le.trans htτ) z)
    · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero, norm_zero]
      exact div_nonneg hN (Real.sqrt_nonneg _)
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ‖ ≤ M * N / Real.sqrt s := by
    obtain ⟨hi, hmass⟩ := complexFibreFrozenCorrectedCountedKernel_row_mass_le
      C σ hSmooth L P A H ED (htime s hs).1 (htime s hs).2 x
    calc
      _ ≤ ∫ z, ‖Hcorr (t - s) x z‖ * (N / Real.sqrt s) ∂μ := by
        apply norm_integral_le_of_norm_le (hi.mul_const (N / Real.sqrt s))
        exact Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hraw s hs z) (norm_nonneg _)
      _ = (∫ z, ‖Hcorr (t - s) x z‖ ∂μ) * (N / Real.sqrt s) := integral_mul_const _ _
      _ ≤ M * (N / Real.sqrt s) :=
        mul_le_mul_of_nonneg_right hmass (div_nonneg hN (Real.sqrt_nonneg _))
      _ = M * N / Real.sqrt s := by ring
  let W : ℝ → ℂ := fun s => ∫ z,
    (if t - s ∈ Ioc 0 τglobal then Hcorr (t - s) x z else 0) * Fc s z y ∂μ
  have hprod : Measurable (fun p : ℝ × Z =>
      (if t - p.1 ∈ Ioc 0 τglobal then Hcorr (t - p.1) x p.2 else 0) * Fc p.1 p.2 y) :=
    ((measurable_complexFibreCorrectedCountedKernel_positiveWindow C σ hSmooth L P A H ED).comp
      (show Measurable (fun p : ℝ × Z => (t - p.1, x, p.2)) from by fun_prop)).mul
      ((measurable_complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ LD β).comp
        (show Measurable (fun p : ℝ × Z => (p.1, p.2, y)) from by fun_prop))
  have hWm : AEStronglyMeasurable W (volume.restrict (Ioo 0 t)) :=
    (hprod.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun s => ∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ)
      (volume.restrict (Ioo 0 t)) := by
    apply hWm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change (∫ z,
      (if t - s ∈ Ioc 0 τglobal then Hcorr (t - s) x z else 0) * Fc s z y ∂μ) = _
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [if_pos (htime s hs),
        complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
          ⟨hs.1, hs.2.le.trans htlocal⟩ z y]
  refine ⟨?_, hbound⟩
  apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (M * N)).mono' hm
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
    simpa only [div_eq_mul_inv] using hbound s hs


/-! ### Hypothesis-form variants (explicit time windows) -/

theorem receivedLocalDefect_convolution_integrable_hf
    (hβ : ∀ y, ‖β y‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1)
    {τ N : ℝ} (hN : 0 ≤ N) (hdef : (∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → ∀ x : P.frames × ℂ, ‖complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ t x y‖ ≤ N / Real.sqrt t)) :
    ∀ t > 0, t ≤ τ → t ≤ τlocal → t ≤ τglobal →
      ∀ (x : Z) (y : ℂ),
        IntegrableOn (fun s => ∫ z,
          Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ) (Ioo 0 t) ∧
        (∀ s ∈ Ioo 0 t,
          ‖∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ‖ ≤ M * N / Real.sqrt s) := by
  classical
  intro t ht htτ htlocal htglobal x y
  have htime (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 τglobal :=
    ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans htglobal⟩
  have hraw (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Z) :
      ‖Kdef s z y * (β y : ℂ)‖ ≤ N / Real.sqrt s := by
    by_cases hy : y ∈ tsupport β
    · have hβc : ‖(β y : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real] using hβ y
      exact (complexFibreReceivedLocalDefectKernel_mul_source_norm_le
        C σ hSmooth L P A H j ψ s z y (β y : ℂ) hβc).trans
        (hdef y (hflat y hy) s hs.1 (hs.2.le.trans htτ) z)
    · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero, norm_zero]
      exact div_nonneg hN (Real.sqrt_nonneg _)
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ‖ ≤ M * N / Real.sqrt s := by
    obtain ⟨hi, hmass⟩ := complexFibreFrozenCorrectedCountedKernel_row_mass_le
      C σ hSmooth L P A H ED (htime s hs).1 (htime s hs).2 x
    calc
      _ ≤ ∫ z, ‖Hcorr (t - s) x z‖ * (N / Real.sqrt s) ∂μ := by
        apply norm_integral_le_of_norm_le (hi.mul_const (N / Real.sqrt s))
        exact Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hraw s hs z) (norm_nonneg _)
      _ = (∫ z, ‖Hcorr (t - s) x z‖ ∂μ) * (N / Real.sqrt s) := integral_mul_const _ _
      _ ≤ M * (N / Real.sqrt s) :=
        mul_le_mul_of_nonneg_right hmass (div_nonneg hN (Real.sqrt_nonneg _))
      _ = M * N / Real.sqrt s := by ring
  let W : ℝ → ℂ := fun s => ∫ z,
    (if t - s ∈ Ioc 0 τglobal then Hcorr (t - s) x z else 0) * Fc s z y ∂μ
  have hprod : Measurable (fun p : ℝ × Z =>
      (if t - p.1 ∈ Ioc 0 τglobal then Hcorr (t - p.1) x p.2 else 0) * Fc p.1 p.2 y) :=
    ((measurable_complexFibreCorrectedCountedKernel_positiveWindow C σ hSmooth L P A H ED).comp
      (show Measurable (fun p : ℝ × Z => (t - p.1, x, p.2)) from by fun_prop)).mul
      ((measurable_complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ LD β).comp
        (show Measurable (fun p : ℝ × Z => (p.1, p.2, y)) from by fun_prop))
  have hWm : AEStronglyMeasurable W (volume.restrict (Ioo 0 t)) :=
    (hprod.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun s => ∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ)
      (volume.restrict (Ioo 0 t)) := by
    apply hWm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    change (∫ z,
      (if t - s ∈ Ioc 0 τglobal then Hcorr (t - s) x z else 0) * Fc s z y ∂μ) = _
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [if_pos (htime s hs),
        complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
          ⟨hs.1, hs.2.le.trans htlocal⟩ z y]
  refine ⟨?_, hbound⟩
  apply ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (M * N)).mono' hm
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
    simpa only [div_eq_mul_inv] using hbound s hs

end ArithCoh.Archimedean.UHG.L