module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Archimedean.ComplexFibreFrozenResidualSupport
public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrixContinuity
public import RequestProject.Archimedean.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Archimedean.HeatKernelParametrixSeriesEquation
public import RequestProject.Archimedean.FiniteChartSchurConvolution

/-! The literal counted Volterra correction is the Bochner convolution of
the genuine finite-chart Q family with the actual residual resolvent. This
identifies the already constructed correction operator without defining a
second corrected heat family. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenCorrectionOperatorPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenCorrectionOperatorIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenCorrectionOperatorIndexDecidableEq : DecidableEq P.frames := Classical.decEq _

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Qker" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "Eker" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "B" => complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H
local notation "F" => complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H

def complexFibreFrozenHeatEntryFamily (t : ℝ) (i j : P.frames) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) := by
  classical
  exact if ht : 0 < t ∧ t ≤ 1 then
    complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht.1 ht.2
  else L2SchurKernel.zeroKernel

local notation "S" => complexFibreFrozenHeatEntryFamily C σ hSmooth L P A H

theorem complexFibreFrozenHeatEntryFamily_kernel_window
    (t : ℝ) (i j : P.frames) (x y : ℂ) :
    (S t i j).kernel x y = if t ∈ Ioc 0 1 then Qker t (i, x) (j, y) else 0 := by
  classical
  by_cases ht : 0 < t ∧ t ≤ 1
  · simp only [complexFibreFrozenHeatEntryFamily, dif_pos ht,
      complexFibreFrozenChartEntrySchurKernel_kernel,
      complexFibreFrozenCountedChartKernel, mem_Ioc, if_pos ht]
  · simp only [complexFibreFrozenHeatEntryFamily, dif_neg ht,
      L2SchurKernel.zeroKernel, mem_Ioc, if_neg ht]

theorem complexFibreFrozenHeatEntryFamily_kernel
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (i j : P.frames) (x y : ℂ) :
    (S t i j).kernel x y = Qker t (i, x) (j, y) := by
  rw [complexFibreFrozenHeatEntryFamily_kernel_window, if_pos ⟨ht, ht1⟩]

theorem complexFibreFrozenHeatEntryFamily_matrix (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    finiteChartSchurMatrix (S t) = Q t := by
  classical
  rw [complexFibreFrozenChartKernelOperator_eq_schurMatrix C σ hSmooth L P A H t ht ht1]
  congr 1
  funext i j
  simp only [complexFibreFrozenHeatEntryFamily, dif_pos (show 0 < t ∧ t ≤ 1 from ⟨ht, ht1⟩)]

theorem complexFibreFrozenHeatEntryFamily_operator
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (i j : P.frames) (u : ChartL2) :
    (S t i j).operator u = Q t (Pi.single j u) i := by
  rw [← complexFibreFrozenHeatEntryFamily_matrix C σ hSmooth L P A H t ht ht1,
    finiteChartSchurMatrix_apply_single]

theorem complexFibreFrozenCounted_envelope_short :
    MeasureHeatKernelEnvelope μ Qker (fun _ => B) τ :=
  heatKernelEnvelope_restrict_time μ
    (complexFibreFrozenCounted_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H)

theorem complexFibreFrozenHeatEntryFamily_envelope (i j : P.frames) :
    MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun t => (S t i j).kernel)
      (fun _ => B) τ := by
  have h := finiteChartKernelEnvelope_entry P.frames
    (complexFibreFrozenCounted_envelope_short C σ hSmooth L P A H) i j
  have he (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
      (S t i j).kernel = fun x y => Qker t (i, x) (j, y) := by
    funext x y
    exact complexFibreFrozenHeatEntryFamily_kernel C σ hSmooth L P A H t ht
      (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H)) i j x y
  refine
    { measurable := ?_
      nonneg := h.nonneg
      row_integrable := ?_
      column_integrable := ?_
      row_mass := ?_
      column_mass := ?_
      sup_bound := ?_ }
  · simp_rw [complexFibreFrozenHeatEntryFamily_kernel_window]
    exact h.measurable.piecewise (measurableSet_Ioc.preimage measurable_fst) measurable_const
  · intro t ht htτ x
    rw [he t ht htτ]
    exact h.row_integrable t ht htτ x
  · intro t ht htτ y
    rw [he t ht htτ]
    exact h.column_integrable t ht htτ y
  · intro t ht htτ x
    rw [he t ht htτ]
    exact h.row_mass t ht htτ x
  · intro t ht htτ y
    rw [he t ht htτ]
    exact h.column_mass t ht htτ y
  · intro t ht htτ x y
    rw [he t ht htτ]
    exact h.sup_bound t ht htτ x y

theorem complexFibreFrozenHeatEntryComposition_aestronglyMeasurable
    (i k j : P.frames) (u : ChartL2) (t : ℝ) (htτ : t ≤ τ) :
    AEStronglyMeasurable (fun s =>
      (S (t - s) i k).operator ((F s k j).operator u))
      (volume.restrict (Ioo 0 t)) := by
  classical
  let v : ℝ → ChartL2 := fun s => (F s k j).operator u
  have hv : AEStronglyMeasurable v (volume.restrict (Ioo 0 t)) :=
    complexFibreFrozenResidualResolventEntryFamily_aestronglyMeasurable C σ hSmooth L P A H k j u t htτ
  let w : ℝ → (P.frames → ChartL2) := fun s : ℝ =>
    (Pi.single k (v s) : P.frames → ChartL2)
  have hsingle : AEStronglyMeasurable w
      (volume.restrict (Ioo 0 t)) :=
    (show Continuous (fun w : ChartL2 => (Pi.single k w : P.frames → ChartL2)) from
      continuous_single (A := fun _ : P.frames => ChartL2) k).comp_aestronglyMeasurable
        (f := fun s : ℝ => v s) hv
  have hm := (continuous_apply i).comp_aestronglyMeasurable
    (positiveStrongAction_shift_aestronglyMeasurable Q
      (fun w _ ht => complexFibreFrozenChartKernelOperator_continuousAt C σ hSmooth L P A H w ht)
      w t hsingle)
  apply hm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (complexFibreFrozenHeatEntryFamily_operator C σ hSmooth L P A H
    (t - s) (sub_pos.mpr hs.2)
    ((sub_le_self t hs.1.le).trans (htτ.trans
      (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))) i k (v s)).symm

theorem complexFibreFrozenChartResolvent_convolution_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    IntegrableOn (fun s => Q (t - s) (Φ s u)) (Ioo 0 t) := by
  classical
  have hpq : IntegrableOn (fun s => B * (2 * b / Real.sqrt s)) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => B * (2 * b / Real.sqrt s))
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt ht).const_mul (B * (2 * b)) using 1
    funext s
    ring
  have hi (i k j : P.frames) : IntegrableOn
      (fun s => (S (t - s) i k).operator ((F s k j).operator (u j))) (Ioo 0 t) := by
    apply (hpq.mul_const ‖u j‖).mono'
      (complexFibreFrozenHeatEntryComposition_aestronglyMeasurable C σ hSmooth L P A H i k j (u j) t htτ)
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
      schur_comp_apply_le_of_envelopes (fun r => S r i k) (fun r => F r k j)
        (complexFibreFrozenHeatEntryFamily_envelope C σ hSmooth L P A H i k)
        (complexFibreFrozenResidualResolventEntryFamily_envelope C σ hSmooth L P A H k j) htτ hs (u j))
  have hall : IntegrableOn
      (fun s => finiteChartSchurMatrix (S (t - s)) (finiteChartSchurMatrix (F s) u)) (Ioo 0 t) := by
    apply integrable_pi_iff.mpr
    intro i
    have hsum := integrable_finset_sum (Finset.univ : Finset P.frames)
      (fun k _ => integrable_finset_sum (Finset.univ : Finset P.frames) (fun j _ => hi i k j))
    simpa only [finiteChartSchurMatrix_apply, map_sum] using hsum
  apply hall.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change finiteChartSchurMatrix (S (t - s)) (finiteChartSchurMatrix (F s) u) = Q (t - s) (Φ s u)
  rw [complexFibreFrozenHeatEntryFamily_matrix C σ hSmooth L P A H (t - s) (sub_pos.mpr hs.2)
      ((sub_le_self t hs.1.le).trans (htτ.trans
        (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))),
    complexFibreFrozenResidualResolventEntryFamily_matrix C σ hSmooth L P A H s hs.1 (hs.2.le.trans htτ)]

theorem complexFibreFrozenVolterraCorrection_kernel_convolution
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (i j : P.frames) (x y : ℂ) :
    (finiteChartSchurKernelEntry P.frames
      (complexFibreFrozenVolterraCorrectionSchur C σ hSmooth L P A H t ht htτ) i j).kernel x y =
      ∫ s in Ioo 0 t, ∑ k : P.frames, ∫ z : ℂ,
        (S (t - s) i k).kernel x z * (F s k j).kernel z y := by
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H)
  have hq := (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H t htτ).trans_lt
    (by norm_num : (1 : ℝ) / 2 < 1)
  change measureHeatParametrixTail μ Qker Eker 0 t (i, x) (j, y) = _
  have hscalar := measureHeatConvolution_parametrixResidualSum μ
    (complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le
    (complexFibreFrozenCounted_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H) ht ht1 hq (i, x) (j, y)
  calc
    _ = measureHeatConvolution μ Qker (measureHeatResidualSum μ Eker) t (i, x) (j, y) := by
      simpa only [measureHeatParametrixTail, Nat.add_zero] using hscalar.symm
    _ = _ := by
      unfold measureHeatConvolution
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have hsτ : s ≤ τ := hs.2.le.trans htτ
      have hi := integrable_measureHeatConvolution_spatial μ
        (complexFibreFrozenCounted_envelope_short C σ hSmooth L P A H)
        (complexFibreFrozenResidualSeriesLocal_envelope C σ hSmooth L P A H)
        htτ hs (i, x) (j, y)
      calc
        _ = ∫ p, Qker (t - s) (i, x) p * measureHeatResidualSumLocal μ Eker τ s p (j, y) ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun p => by
            change Qker (t - s) (i, x) p * measureHeatResidualSum μ Eker s p (j, y) =
              Qker (t - s) (i, x) p * measureHeatResidualSumLocal μ Eker τ s p (j, y)
            rw [measureHeatResidualSumLocal_eq μ Eker τ s hs.1 hsτ])
        _ = ∑ k : P.frames, ∫ z : ℂ,
            Qker (t - s) (i, x) (k, z) * measureHeatResidualSumLocal μ Eker τ s (k, z) (j, y) :=
          integral_finiteChartPlaneMeasure P.frames _ hi
        _ = _ := by
          simp only [complexFibreFrozenHeatEntryFamily_kernel C σ hSmooth L P A H
            (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans ht1),
            complexFibreFrozenResidualResolventEntryFamily_kernel]

theorem complexFibreFrozenVolterraCorrectionArray_eq_convolution
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : P.frames → ChartL2) :
    complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H t u =
      ∫ s in Ioo 0 t, Q (t - s) (Φ s u) := by
  classical
  let G := finiteChartSchurKernelEntry P.frames
    (complexFibreFrozenVolterraCorrectionSchur C σ hSmooth L P A H t ht htτ)
  have hpq : IntegrableOn (fun s => B * (2 * b / Real.sqrt s)) (Ioo 0 t) := by
    change Integrable (fun s : ℝ => B * (2 * b / Real.sqrt s))
      ((volume : Measure ℝ).restrict (Ioo 0 t))
    convert (integrableOn_chartHeatTime_inv_sqrt ht).const_mul (B * (2 * b)) using 1
    funext s
    ring
  have hconv := finiteChartSchurMatrix_timeConvolution_operator S F G
    (complexFibreFrozenHeatEntryFamily_envelope C σ hSmooth L P A H)
    (complexFibreFrozenResidualResolventEntryFamily_envelope C σ hSmooth L P A H)
    ht htτ hpq (fun _ => complexFibreFrozenResidualPlaneSupport C σ hSmooth L P)
    (fun _ => complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P)
    (fun i k s hs hsτ x hx z => by
      rw [complexFibreFrozenHeatEntryFamily_kernel C σ hSmooth L P A H s hs
        (hsτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))]
      exact complexFibreFrozenChartKernel_target_zero_of_notMem_planeSupport
        C σ hSmooth L P A i k s hx z)
    (fun i j x y => complexFibreFrozenVolterraCorrection_kernel_convolution C σ hSmooth L P A H ht htτ i j x y)
    (fun i k j v => complexFibreFrozenHeatEntryComposition_aestronglyMeasurable C σ hSmooth L P A H i k j v t htτ)
    u
  have hG : finiteChartSchurMatrix G u =
      complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H t u := by
    simp only [complexFibreFrozenVolterraCorrectionArray, dif_pos (show 0 < t ∧ t ≤ τ from ⟨ht, htτ⟩),
      finiteChartSchurOperator, G]
  rw [← hG]
  refine hconv.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change finiteChartSchurMatrix (S (t - s)) (finiteChartSchurMatrix (F s) u) = Q (t - s) (Φ s u)
  rw [complexFibreFrozenHeatEntryFamily_matrix C σ hSmooth L P A H (t - s) (sub_pos.mpr hs.2)
      ((sub_le_self t hs.1.le).trans (htτ.trans
        (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H))),
    complexFibreFrozenResidualResolventEntryFamily_matrix C σ hSmooth L P A H s hs.1 (hs.2.le.trans htτ)]

end ArithCoh.Archimedean
