module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectMeasurable
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Archimedean.HeatRectangularForcingContinuity
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectConvolutionContinuity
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

/-! Joint spatial continuity of the literal counted heat convolved with a
source-localized received defect. Every domination constant comes from the
actual local defect, compact receiving coefficients, and corrected Schur
kernel. The source cutoff is retained throughout the final formula. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

private theorem continuous_counted_rectangular_of_entries
    {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    (F : (ι × ℂ) → ℂ → ℂ)
    (hF : ∀ i, Continuous (fun p : ℂ × ℂ => F (i, p.1) p.2)) :
    Continuous (fun p : (ι × ℂ) × ℂ => F p.1 p.2) := by
  have haux : Continuous (fun p : ι × (ℂ × ℂ) => F (p.1, p.2.1) p.2.2) :=
    continuous_prod_of_discrete_left.mpr hF
  have hmap : Continuous (fun p : (ι × ℂ) × ℂ => (p.1.1, (p.1.2, p.2))) := by fun_prop
  exact haux.comp hmap

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedDefectConvolutionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance receivedDefectConvolutionIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance receivedDefectConvolutionIndexTopology : TopologicalSpace P.frames := ⊥
local instance receivedDefectConvolutionIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "Z" => P.frames × ℂ
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τglobal" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "M" => complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A H ED

private theorem corrected_counted_positive_continuousOn :
    ContinuousOn (fun p : ℝ × Z × Z => Hcorr p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Ioc 0 τglobal} := by
  intro p hp
  have hc := complexFibreFrozenCorrectedCountedKernel_stripContinuous C σ hSmooth L P A H ED
    (p.1 / 2) (half_pos hp.1) p ⟨(half_lt_self hp.1).le, hp.2⟩
  apply hc.mono_of_mem_nhdsWithin
  have hlo : ∀ᶠ q : ℝ × Z × Z in 𝓝 p, p.1 / 2 < q.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (half_lt_self hp.1))
  filter_upwards [nhdsWithin_le_nhds hlo, self_mem_nhdsWithin] with q hq hqI
  exact ⟨hq.le, hqI.2⟩

private theorem corrected_counted_positive_measurable :
    Measurable (fun p : ℝ × Z × Z =>
      if p.1 ∈ Ioc 0 τglobal then Hcorr p.1 p.2.1 p.2.2 else 0) := by
  classical
  simpa only [Set.piecewise, Set.mem_setOf_eq] using
    (corrected_counted_positive_continuousOn C σ hSmooth L P A H ED).measurable_piecewise
      (continuous_const (y := (0 : ℂ))).continuousOn
      (measurableSet_Ioc.preimage measurable_fst)

private theorem corrected_counted_fixed_sup {r : ℝ} (hr : 0 < r) (hrτ : r ≤ τglobal) :
    ∃ B ≥ 0, ∀ x y : Z, ‖Hcorr r x y‖ ≤ B := by
  let B₀ := ED.B
  let b := ED.b
  let c := B₀ / r + (4 * B₀ * b / Real.sqrt r) * (1 - 2 * Real.pi * b * Real.sqrt r)⁻¹
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro x y
  have hB₀ := (ED.B_pos).le
  have hb := (ED.b_pos).le
  have hr1 := hrτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
  have hsmall : 2 * Real.pi * b * Real.sqrt r < 1 :=
    (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED r hrτ).trans_lt (by norm_num)
  have hbound :
      ‖(complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED r hr hrτ).kernel x y‖ ≤ c :=
    measureHeatCorrectedSchurKernel_sup_bound μ hB₀ hb
      (ED.envQ)
      (ED.envE) hr hr1 hsmall x y
  rw [complexFibreFrozenCorrectedCountedSchur_kernel] at hbound
  exact hbound.trans (le_max_left _ _)

variable (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)
  (β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))

local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "ζ" => complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j
local notation "Kdef" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ
local notation "Fc" => complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ LD β

private theorem received_defect_clipped_fixed_continuous
    {s : ℝ} (hs : s ∈ Ioc 0 τlocal) :
    Continuous (fun p : Z × ℂ => Fc s p.1 p.2) := by
  have hi (i : P.frames) : Continuous (fun p : ℂ × ℂ => Fc s (i, p.1) p.2) := by
    have hmap : Continuous (fun p : ℂ × ℂ => (s, p.1, p.2)) := by fun_prop
    have hc := (continuousOn_complexFibreReceivedLocalDefectKernel_entry
      C σ hSmooth L P A H j ψ hψ LD i).comp_continuous hmap (fun _ => hs)
    have hβ : Continuous (fun p : ℂ × ℂ => (β p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (β.contDiff.continuous.comp continuous_snd)
    simpa only [complexFibreReceivedLocalDefectClippedKernel, if_pos hs] using hc.mul hβ
  exact continuous_counted_rectangular_of_entries (Fc s) hi

theorem exists_complexFibreReceivedLocalDefect_convolution_continuous
    (hβ : ∀ y, ‖β y‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∀ t > 0, t ≤ τ → t ≤ τlocal → t ≤ τglobal →
      ∀ i : P.frames, Continuous (fun p : ℂ × ℂ =>
        ∫ s in Ioo 0 t, ∫ z,
          Hcorr (t - s) (i, p.1) z * (Kdef s z p.2 * (β p.2 : ℂ)) ∂μ) := by
  classical
  obtain ⟨τ, hτ, hτ1, N, hN, hdef⟩ :=
    exists_complexFibreReceivedLocalDefectKernel_halfPower_bound C σ hSmooth L P A H j ψ hψ hd
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro t ht htτ htlocal htglobal i
  let U : Set ℂ := ⋃ k : P.frames, complexFibreReceivingOverlapCompact C σ hSmooth L P k j ζ
  let S : Set Z := univ ×ˢ U
  have hU : IsCompact U := isCompact_iUnion fun k =>
    complexFibreReceivingOverlapCompact_isCompact C σ hSmooth L P k j ζ
  have hS : MeasurableSet S := MeasurableSet.univ.prod hU.measurableSet
  have hfinite : μ S ≠ ⊤ := by
    change finiteChartPlaneMeasure P.frames (univ ×ˢ U) ≠ ⊤
    rw [finiteChartPlaneMeasure, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hU.measure_ne_top
  let Kwin : ℝ → ℂ → Z → ℂ := fun r x z =>
    if r ∈ Ioc 0 τglobal then Hcorr r (i, x) z else 0
  have hKm : Measurable (fun p : ℝ × ℂ × Z => Kwin p.1 p.2.1 p.2.2) :=
    (corrected_counted_positive_measurable C σ hSmooth L P A H ED).comp
      (show Measurable (fun p : ℝ × ℂ × Z => (p.1, (i, p.2.1), p.2.2)) from by fun_prop)
  have htime (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 τglobal :=
    ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans htglobal⟩
  have hKc (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (fun p : ℂ × Z => Kwin (t - s) p.1 p.2) := by
    have hmap : Continuous (fun p : ℂ × Z => (t - s, (i, p.1), p.2)) := by fun_prop
    have hc := (corrected_counted_positive_continuousOn C σ hSmooth L P A H ED).comp_continuous
      hmap (fun _ => htime s hs)
    simpa only [Kwin, if_pos (htime s hs)] using hc
  have hKsup (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ B ≥ 0, ∀ x z, ‖Kwin (t - s) x z‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := corrected_counted_fixed_sup C σ hSmooth L P A H ED
      (htime s hs).1 (htime s hs).2
    refine ⟨B, hB, fun x z => ?_⟩
    simpa only [Kwin, if_pos (htime s hs)] using hb (i, x) z
  have hFbound (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Z) (y : ℂ) : ‖Fc s z y‖ ≤ N / Real.sqrt s := by
    rw [complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
      ⟨hs.1, hs.2.le.trans htlocal⟩ z y]
    by_cases hy : y ∈ tsupport β
    · have hβc : ‖(β y : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real] using hβ y
      exact (complexFibreReceivedLocalDefectKernel_mul_source_norm_le
        C σ hSmooth L P A H j ψ s z y (β y : ℂ) hβc).trans
        (hdef y (hflat y hy) s hs.1 (hs.2.le.trans htτ) z)
    · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero, norm_zero]
      exact div_nonneg hN (Real.sqrt_nonneg _)
  have hKint (s : ℝ) (hs : s ∈ Ioo 0 t) (x : ℂ) : Integrable (Kwin (t - s) x) μ := by
    apply (integrable_norm_iff
      (((hKc s hs).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)).mp
    simpa only [Kwin, if_pos (htime s hs)] using
      (complexFibreFrozenCorrectedCountedKernel_row_mass_le C σ hSmooth L P A H ED
        (htime s hs).1 (htime s hs).2 (i, x)).1
  have hKmass (s : ℝ) (hs : s ∈ Ioo 0 t) (x : ℂ) :
      (∫ z, ‖Kwin (t - s) x z‖ ∂μ) ≤ M := by
    simpa only [Kwin, if_pos (htime s hs)] using
      (complexFibreFrozenCorrectedCountedKernel_row_mass_le C σ hSmooth L P A H ED
        (htime s hs).1 (htime s hs).2 (i, x)).2
  have hFs (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Z) (y : ℂ) (hz : z ∉ S) : Fc s z y = 0 := by
    have hz' : z.2 ∉ complexFibreReceivingOverlapCompact C σ hSmooth L P z.1 j ζ := by
      intro h
      exact hz ⟨mem_univ _, mem_iUnion.mpr ⟨z.1, h⟩⟩
    rw [complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
      ⟨hs.1, hs.2.le.trans htlocal⟩ z y]
    rw [complexFibreReceivedLocalDefectKernel_target_zero C σ hSmooth L P A H j ψ z.1 s y hz', zero_mul]
  have hc := continuous_rectangular_heat_forcing μ Kwin Fc ht hN hS hfinite hKm
    (measurable_complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ LD β)
    hKc (fun s hs => received_defect_clipped_fixed_continuous C σ hSmooth L P A H j ψ hψ LD β
      ⟨hs.1, hs.2.le.trans htlocal⟩) hKsup hFbound hKint hKmass hFs
  have heq : (fun p : ℂ × ℂ => ∫ s in Ioo 0 t, ∫ z, Kwin (t - s) p.1 z * Fc s z p.2 ∂μ) =
      (fun p : ℂ × ℂ => ∫ s in Ioo 0 t, ∫ z,
        Hcorr (t - s) (i, p.1) z * (Kdef s z p.2 * (β p.2 : ℂ)) ∂μ) := by
    funext p
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show Kwin (t - s) p.1 z = Hcorr (t - s) (i, p.1) z by
        simp only [Kwin, if_pos (htime s hs)],
        complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
          ⟨hs.1, hs.2.le.trans htlocal⟩ z p.2]
  rw [heq] at hc
  exact hc


/-! ### Hypothesis-form variants (explicit time windows) -/

theorem receivedLocalDefect_convolution_continuous_hf
    (hβ : ∀ y, ‖β y‖ ≤ 1) {d : ℝ} (hd : 0 < d)
    (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1)
    {τ N : ℝ} (hN : 0 ≤ N) (hdef : (∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ τ → ∀ x : P.frames × ℂ, ‖complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ t x y‖ ≤ N / Real.sqrt t)) :
    ∀ t > 0, t ≤ τ → t ≤ τlocal → t ≤ τglobal →
      ∀ i : P.frames, Continuous (fun p : ℂ × ℂ =>
        ∫ s in Ioo 0 t, ∫ z,
          Hcorr (t - s) (i, p.1) z * (Kdef s z p.2 * (β p.2 : ℂ)) ∂μ) := by
  classical
  intro t ht htτ htlocal htglobal i
  let U : Set ℂ := ⋃ k : P.frames, complexFibreReceivingOverlapCompact C σ hSmooth L P k j ζ
  let S : Set Z := univ ×ˢ U
  have hU : IsCompact U := isCompact_iUnion fun k =>
    complexFibreReceivingOverlapCompact_isCompact C σ hSmooth L P k j ζ
  have hS : MeasurableSet S := MeasurableSet.univ.prod hU.measurableSet
  have hfinite : μ S ≠ ⊤ := by
    change finiteChartPlaneMeasure P.frames (univ ×ˢ U) ≠ ⊤
    rw [finiteChartPlaneMeasure, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) hU.measure_ne_top
  let Kwin : ℝ → ℂ → Z → ℂ := fun r x z =>
    if r ∈ Ioc 0 τglobal then Hcorr r (i, x) z else 0
  have hKm : Measurable (fun p : ℝ × ℂ × Z => Kwin p.1 p.2.1 p.2.2) :=
    (corrected_counted_positive_measurable C σ hSmooth L P A H ED).comp
      (show Measurable (fun p : ℝ × ℂ × Z => (p.1, (i, p.2.1), p.2.2)) from by fun_prop)
  have htime (s : ℝ) (hs : s ∈ Ioo 0 t) : t - s ∈ Ioc 0 τglobal :=
    ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans htglobal⟩
  have hKc (s : ℝ) (hs : s ∈ Ioo 0 t) : Continuous (fun p : ℂ × Z => Kwin (t - s) p.1 p.2) := by
    have hmap : Continuous (fun p : ℂ × Z => (t - s, (i, p.1), p.2)) := by fun_prop
    have hc := (corrected_counted_positive_continuousOn C σ hSmooth L P A H ED).comp_continuous
      hmap (fun _ => htime s hs)
    simpa only [Kwin, if_pos (htime s hs)] using hc
  have hKsup (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ B ≥ 0, ∀ x z, ‖Kwin (t - s) x z‖ ≤ B := by
    obtain ⟨B, hB, hb⟩ := corrected_counted_fixed_sup C σ hSmooth L P A H ED
      (htime s hs).1 (htime s hs).2
    refine ⟨B, hB, fun x z => ?_⟩
    simpa only [Kwin, if_pos (htime s hs)] using hb (i, x) z
  have hFbound (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Z) (y : ℂ) : ‖Fc s z y‖ ≤ N / Real.sqrt s := by
    rw [complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
      ⟨hs.1, hs.2.le.trans htlocal⟩ z y]
    by_cases hy : y ∈ tsupport β
    · have hβc : ‖(β y : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real] using hβ y
      exact (complexFibreReceivedLocalDefectKernel_mul_source_norm_le
        C σ hSmooth L P A H j ψ s z y (β y : ℂ) hβc).trans
        (hdef y (hflat y hy) s hs.1 (hs.2.le.trans htτ) z)
    · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero, norm_zero]
      exact div_nonneg hN (Real.sqrt_nonneg _)
  have hKint (s : ℝ) (hs : s ∈ Ioo 0 t) (x : ℂ) : Integrable (Kwin (t - s) x) μ := by
    apply (integrable_norm_iff
      (((hKc s hs).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)).mp
    simpa only [Kwin, if_pos (htime s hs)] using
      (complexFibreFrozenCorrectedCountedKernel_row_mass_le C σ hSmooth L P A H ED
        (htime s hs).1 (htime s hs).2 (i, x)).1
  have hKmass (s : ℝ) (hs : s ∈ Ioo 0 t) (x : ℂ) :
      (∫ z, ‖Kwin (t - s) x z‖ ∂μ) ≤ M := by
    simpa only [Kwin, if_pos (htime s hs)] using
      (complexFibreFrozenCorrectedCountedKernel_row_mass_le C σ hSmooth L P A H ED
        (htime s hs).1 (htime s hs).2 (i, x)).2
  have hFs (s : ℝ) (hs : s ∈ Ioo 0 t) (z : Z) (y : ℂ) (hz : z ∉ S) : Fc s z y = 0 := by
    have hz' : z.2 ∉ complexFibreReceivingOverlapCompact C σ hSmooth L P z.1 j ζ := by
      intro h
      exact hz ⟨mem_univ _, mem_iUnion.mpr ⟨z.1, h⟩⟩
    rw [complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
      ⟨hs.1, hs.2.le.trans htlocal⟩ z y]
    rw [complexFibreReceivedLocalDefectKernel_target_zero C σ hSmooth L P A H j ψ z.1 s y hz', zero_mul]
  have hc := continuous_rectangular_heat_forcing μ Kwin Fc ht hN hS hfinite hKm
    (measurable_complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ LD β)
    hKc (fun s hs => received_defect_clipped_fixed_continuous C σ hSmooth L P A H j ψ hψ LD β
      ⟨hs.1, hs.2.le.trans htlocal⟩) hKsup hFbound hKint hKmass hFs
  have heq : (fun p : ℂ × ℂ => ∫ s in Ioo 0 t, ∫ z, Kwin (t - s) p.1 z * Fc s z p.2 ∂μ) =
      (fun p : ℂ × ℂ => ∫ s in Ioo 0 t, ∫ z,
        Hcorr (t - s) (i, p.1) z * (Kdef s z p.2 * (β p.2 : ℂ)) ∂μ) := by
    funext p
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [show Kwin (t - s) p.1 z = Hcorr (t - s) (i, p.1) z by
        simp only [Kwin, if_pos (htime s hs)],
        complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ LD β
          ⟨hs.1, hs.2.le.trans htlocal⟩ z p.2]
  rw [heq] at hc
  exact hc

end ArithCoh.Archimedean.UHG.L