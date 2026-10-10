module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedArraySemigroup

/-! Transfer the actual corrected-array factorization and restricted-time
semigroup law to its genuine counted-plane Schur operator. The assemble
and slice maps are inverse on their actual L2 carriers. No replacement
Hilbert structure on the finite Pi array is introduced. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedCountedSemigroupPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedCountedSemigroupIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "C₀" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H
local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

theorem complexFibreFrozenCorrectedCountedSchur_eq_array_comp
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).operator = (U).comp ((Q t - Correction t).comp V) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg
    (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => U (T (V f)))
    (complexFibreFrozenCorrectedArray_eq_counted_comp C σ hSmooth L P A H t ht htτ)
  change U (Q t (V f) - Correction t (V f)) =
    U (V ((S t ht htτ).operator (U (V f)))) at h
  have hUV (w : Lp ℂ 2 μ) : U (V w) = w :=
    finiteChartPlaneL2Assemble_slices P.frames w
  rw [hUV, hUV] at h
  exact h.symm

theorem complexFibreFrozenCorrectedCountedSchur_eq_integratedHeat_comp
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).operator =
      ((U).comp C₀).comp ((Heat t).comp (((R).comp M).comp V)) := by
  rw [complexFibreFrozenCorrectedCountedSchur_eq_array_comp C σ hSmooth L P A H ht htτ,
    complexFibreFrozenCorrectedArray_eq_integratedHeat_comp C σ hSmooth L P A H ht htτ]
  apply ContinuousLinearMap.ext
  intro f
  rfl

theorem complexFibreFrozenCorrectedCountedSchur_semigroup
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hstτ : s + t ≤ τ) :
    (S (s + t) (add_pos hs ht) hstτ).operator =
      (S s hs ((le_add_of_nonneg_right ht.le).trans hstτ)).operator.comp
        (S t ht ((le_add_of_nonneg_left hs.le).trans hstτ)).operator := by
  have hsτ : s ≤ τ := (le_add_of_nonneg_right ht.le).trans hstτ
  have htτ : t ≤ τ := (le_add_of_nonneg_left hs.le).trans hstτ
  have hVU (u : P.frames → ChartL2) : V (U u) = u := by
    funext i
    exact finiteChartPlaneL2Slice_assemble P.frames u i
  rw [complexFibreFrozenCorrectedCountedSchur_eq_array_comp C σ hSmooth L P A H (add_pos hs ht) hstτ,
    complexFibreFrozenCorrectedCountedSchur_eq_array_comp C σ hSmooth L P A H hs hsτ,
    complexFibreFrozenCorrectedCountedSchur_eq_array_comp C σ hSmooth L P A H ht htτ,
    complexFibreFrozenCorrectedArray_semigroup C σ hSmooth L P A H hs ht hstτ]
  apply ContinuousLinearMap.ext
  intro f
  change U ((Q s - Correction s) ((Q t - Correction t) (V f))) =
    U ((Q s - Correction s) (V (U ((Q t - Correction t) (V f)))))
  rw [hVU]

theorem complexFibreFrozenCorrectedCountedSchur_half_time
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).operator =
      (S (t / 2) (half_pos ht) ((half_le_self ht.le).trans htτ)).operator.comp
        (S (t / 2) (half_pos ht) ((half_le_self ht.le).trans htτ)).operator := by
  have h := complexFibreFrozenCorrectedCountedSchur_semigroup C σ hSmooth L P A H
    (half_pos ht) (half_pos ht) (show t / 2 + t / 2 ≤ τ by simpa only [add_halves] using htτ)
  simpa only [add_halves] using h

end ArithCoh.Archimedean
