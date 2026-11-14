module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Archimedean.ComplexFibreFrozenSchurMatrixCompatibility
public import RequestProject.Archimedean.HeatKernelResidualSeriesEnvelope
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import RequestProject.Archimedean.FiniteChartEnvelopeSlice
public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity

/-! Literal total entry kernels for the original residual and the constructed
resolvent. The entry operators are extracted from the original finite chart
maps; all envelopes and measurability statements remain concrete. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResolventEntriesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenResolventEntriesIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenResolventEntriesIndexDecidableEq : DecidableEq P.frames := Classical.decEq _

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "Eker" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualResolvent C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "b" => ED.b

def complexFibreFrozenResidualResolventEntryFamily (t : ℝ) (i j : P.frames) :
    L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) := by
  classical
  exact if ht : 0 < t ∧ t ≤ τ then
    finiteChartSchurKernelEntry P.frames
      (complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H ED t ht.1
        (ht.2.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED))
        ((complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t ht.2).trans_lt
          (by norm_num))) i j
  else L2SchurKernel.zeroKernel

@[simp] theorem complexFibreFrozenResidualResolventEntryFamily_kernel
    (t : ℝ) (i j : P.frames) (x y : ℂ) :
    (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED t i j).kernel x y =
      measureHeatResidualSumLocal μ Eker τ t (i, x) (j, y) := by
  classical
  by_cases ht : 0 < t ∧ t ≤ τ
  · rw [complexFibreFrozenResidualResolventEntryFamily, dif_pos ht,
      measureHeatResidualSumLocal_eq μ Eker τ t ht.1 ht.2]
    rfl
  · simp only [complexFibreFrozenResidualResolventEntryFamily, dif_neg ht,
      L2SchurKernel.zeroKernel, measureHeatResidualSumLocal, mem_Ioc, if_neg ht]

theorem complexFibreFrozenResidualResolventEntryFamily_operator
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (i j : P.frames) (u : ChartL2) :
    (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED t i j).operator u =
      Φ t (Pi.single j u) i := by
  classical
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
  have hq := (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ).trans_lt
    (by norm_num : (1 : ℝ) / 2 < 1)
  rw [complexFibreFrozenResidualResolventEntryFamily, dif_pos ⟨ht, htτ⟩,
    complexFibreFrozenResidualResolvent, dif_pos ⟨ht, ht1, hq⟩]
  exact (finiteChartSchurMatrix_apply_single _ i j u).symm

theorem complexFibreFrozenResidualResolventEntryFamily_matrix
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    finiteChartSchurMatrix (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED t) = Φ t := by
  classical
  have ht1 := htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
  have hq := (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED t htτ).trans_lt
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hwindow : 0 < t ∧ t ≤ τ := ⟨ht, htτ⟩
  have hconvergence : 0 < t ∧ t ≤ 1 ∧ 2 * Real.pi * b * Real.sqrt t < 1 := ⟨ht, ht1, hq⟩
  rw [complexFibreFrozenResidualResolvent, dif_pos hconvergence]
  change finiteChartSchurMatrix (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED t) =
    finiteChartSchurMatrix (finiteChartSchurKernelEntry P.frames
      (complexFibreFrozenResidualResolventSchur C σ hSmooth L P A H ED t ht ht1 hq))
  congr 1
  funext i j
  simp only [complexFibreFrozenResidualResolventEntryFamily, dif_pos hwindow]

theorem complexFibreFrozenResidualCounted_envelope_short :
    MeasureHeatKernelEnvelope μ Eker (fun t => b / Real.sqrt t) τ := by
  have h := heatKernelEnvelope_restrict_time μ
    (ED.envE)
    (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
  have hp : heatResidualProfile b 0 = (fun t => b / Real.sqrt t) := by
    funext t
    simp only [heatResidualProfile, pow_zero, mul_one]
  rw [hp] at h
  exact h

theorem complexFibreFrozenResidualSeriesLocal_envelope :
    MeasureHeatKernelEnvelope μ (measureHeatResidualSumLocal μ Eker τ)
      (fun t => 2 * b / Real.sqrt t) τ :=
  envelope_measureHeatResidualSumLocal μ
    (ED.b_pos).le
    (ED.envE)
    (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)
    (complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED τ le_rfl)

theorem complexFibreFrozenResidualEntryFamily_envelope (i j : P.frames) :
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (fun t => (complexFibreFrozenResidualEntryFamily C σ hSmooth L P A H t i j).kernel)
      (fun t => b / Real.sqrt t) τ := by
  have h := finiteChartKernelEnvelope_entry P.frames
    (complexFibreFrozenResidualCounted_envelope_short C σ hSmooth L P A H ED) i j
  have he (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
      (complexFibreFrozenResidualEntryFamily C σ hSmooth L P A H t i j).kernel =
        fun x y => Eker t (i, x) (j, y) := by
    funext x y
    exact complexFibreFrozenResidualEntryFamily_kernel C σ hSmooth L P A H t ht
      (htτ.trans (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)) i j x y
  refine
    { measurable := ?_
      nonneg := h.nonneg
      row_integrable := ?_
      column_integrable := ?_
      row_mass := ?_
      column_mass := ?_
      sup_bound := ?_ }
  · simp_rw [complexFibreFrozenResidualEntryFamily_kernel_window]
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

theorem complexFibreFrozenResidualResolventEntryFamily_envelope (i j : P.frames) :
    MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (fun t => (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED t i j).kernel)
      (fun t => 2 * b / Real.sqrt t) τ := by
  have he : (fun t => (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED t i j).kernel) =
      (fun t x y => measureHeatResidualSumLocal μ Eker τ t (i, x) (j, y)) := by
    funext t x y
    exact complexFibreFrozenResidualResolventEntryFamily_kernel C σ hSmooth L P A H ED t i j x y
  rw [he]
  exact finiteChartKernelEnvelope_entry P.frames
    (complexFibreFrozenResidualSeriesLocal_envelope C σ hSmooth L P A H ED) i j

theorem complexFibreFrozenResidualResolventEntryFamily_aestronglyMeasurable
    (i j : P.frames) (u : ChartL2) (T : ℝ) (hT : T ≤ τ) :
    AEStronglyMeasurable (fun s =>
      (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED s i j).operator u)
      (volume.restrict (Ioo 0 T)) := by
  classical
  have hm := (continuous_apply i).comp_aestronglyMeasurable
    (complexFibreFrozenResidualResolvent_aestronglyMeasurable C σ hSmooth L P A H ED (Pi.single j u) T hT)
  apply hm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (complexFibreFrozenResidualResolventEntryFamily_operator C σ hSmooth L P A H ED
    s hs.1 (hs.2.le.trans hT) i j u).symm

theorem complexFibreFrozenResidualEntryComposition_aestronglyMeasurable
    (i k j : P.frames) (u : ChartL2) (t : ℝ) (htτ : t ≤ τ) :
    AEStronglyMeasurable (fun s =>
      (complexFibreFrozenResidualEntryFamily C σ hSmooth L P A H (t - s) i k).operator
        ((complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED s k j).operator u))
      (volume.restrict (Ioo 0 t)) := by
  classical
  let v : ℝ → ChartL2 := fun s =>
    (complexFibreFrozenResidualResolventEntryFamily C σ hSmooth L P A H ED s k j).operator u
  have hv : AEStronglyMeasurable v (volume.restrict (Ioo 0 t)) :=
    complexFibreFrozenResidualResolventEntryFamily_aestronglyMeasurable C σ hSmooth L P A H ED k j u t htτ
  let w : ℝ → (P.frames → ChartL2) := fun s : ℝ =>
    (Pi.single k (v s) : P.frames → ChartL2)
  have hsingle : AEStronglyMeasurable w
      (volume.restrict (Ioo 0 t)) :=
    (show Continuous (fun w : ChartL2 => (Pi.single k w : P.frames → ChartL2)) from
      continuous_single (A := fun _ : P.frames => ChartL2) k).comp_aestronglyMeasurable
        (f := fun s : ℝ => v s) hv
  have hm := (continuous_apply i).comp_aestronglyMeasurable
    (complexFibreFrozenResidualChartFamily_shift_aestronglyMeasurable C σ hSmooth L P A H
      w t hsingle)
  apply hm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (complexFibreFrozenResidualEntryFamily_operator C σ hSmooth L P A H
    (t - s) (sub_pos.mpr hs.2)
    ((sub_le_self t hs.1.le).trans (htτ.trans
      (complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED)))
    i k (v s)).symm

end ArithCoh.Archimedean.UHG