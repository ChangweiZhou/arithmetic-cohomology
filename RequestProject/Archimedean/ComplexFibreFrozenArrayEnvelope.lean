module

public import RequestProject.Archimedean.ComplexFibreFrozenEntryEnvelope
public import RequestProject.Archimedean.FiniteChartKernelEnvelope
public import RequestProject.Archimedean.HeatKernelEnvelopeMono

/-! Actual finite chart-array envelopes on the counted disjoint union of
the original coordinate planes. Both constants are derived from the original
metrics, partition and transitions. These are the geometric inputs to the
proved Volterra construction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenArrayEnvelopePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenArrayEnvelopeIndexMeasurable : MeasurableSpace P.frames := ⊤

def complexFibreFrozenCountedChartKernel : ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  fun t x y => complexFibreFrozenChartKernel C σ hSmooth L P A x.1 y.1 t x.2 y.2

def complexFibreFrozenResidualCountedChartKernel : ℝ → (P.frames × ℂ) → (P.frames × ℂ) → ℂ :=
  fun t x y => complexFibreFrozenResidualChartKernel C σ hSmooth L P A H x.1 y.1 t x.2 y.2

private theorem exists_finite_pair_upper {I : Type*} [Fintype I]
    (b : I → I → ℝ) (hb : ∀ i j, 0 ≤ b i j) :
    ∃ B > 0, ∀ i j, b i j ≤ B := by
  classical
  let B := 1 + ∑ i : I, ∑ j : I, b i j
  have hs : 0 ≤ ∑ i : I, ∑ j : I, b i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hb i j))
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, hB, fun i j => ?_⟩
  calc
    b i j ≤ ∑ k : I, b i k := Finset.single_le_sum (fun k _ => hb i k) (Finset.mem_univ j)
    _ ≤ ∑ k : I, ∑ l : I, b k l := Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg (fun l _ => hb k l)) (Finset.mem_univ i)
    _ ≤ B := le_add_of_nonneg_left zero_le_one

include H in
theorem exists_complexFibreFrozenCountedChartKernel_envelope :
    ∃ B > 0, MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
      (complexFibreFrozenCountedChartKernel C σ hSmooth L P A) (fun _ => B) 1 := by
  classical
  choose b hb hentry using exists_complexFibreFrozenChartEntry_envelope C σ hSmooth L P A H
  obtain ⟨B, hB, hbound⟩ := exists_finite_pair_upper b (fun i j => (hb i j).le)
  have hcommon (i j : P.frames) : MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreFrozenChartKernel C σ hSmooth L P A i j) (fun _ => B) 1 :=
    measureHeatKernelEnvelope_mono_profile volume (hentry i j) (fun _ _ _ => hbound i j)
  let D := ((Fintype.card P.frames : ℝ) + 1) * B
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  exact finiteChartArray_envelope P.frames
    (fun t i j x y => complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y)
    (fun _ => B) 1 (fun _ _ _ => hB.le) hcommon

theorem exists_complexFibreFrozenResidualCountedChartKernel_envelope :
    ∃ B > 0, MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
      (complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H)
      (fun t => B / Real.sqrt t) 1 := by
  classical
  choose b hb hentry using exists_complexFibreFrozenResidualChartEntry_envelope C σ hSmooth L P A H
  obtain ⟨B, hB, hbound⟩ := exists_finite_pair_upper b (fun i j => (hb i j).le)
  have hcommon (i j : P.frames) : MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j)
      (fun t => B / Real.sqrt t) 1 :=
    measureHeatKernelEnvelope_mono_profile volume (hentry i j)
      (fun t _ _ => div_le_div_of_nonneg_right (hbound i j) (Real.sqrt_nonneg t))
  let D := ((Fintype.card P.frames : ℝ) + 1) * B
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  have h := finiteChartArray_envelope P.frames
    (fun t i j x y => complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y)
    (fun t => B / Real.sqrt t) 1 (fun t _ _ => div_nonneg hB.le (Real.sqrt_nonneg t)) hcommon
  convert h using 1
  funext t
  dsimp [D]
  ring

end ArithCoh.Archimedean
