module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualOperator
public import RequestProject.Archimedean.ChartCompactResidualL2Continuity

/-! Positive-time continuity and genuine half-power time integrability of
the original weighted residual. Its total extension is zero at nonpositive
times; no continuity at zero is used. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualTimeIntegralPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreLocalFrozenResidualFamily (j : P.frames) (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  chartCompactResidualSchurFamily (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibreFrozenResidualSourceCutoff_norm_le C σ hSmooth L P j) t

theorem complexFibreLocalFrozenResidualFamily_eq (j : P.frames) (t : ℝ) (ht : 0 < t) :
    complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j t =
      complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht :=
  chartCompactResidualSchurFamily_eq _ _ _ _ _ _ _ _ _ t ht

def complexFibreFrozenResidualOperatorTotal (t : ℝ) :
    ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  if ht : 0 < t then complexFibreFrozenResidualOperator C σ hSmooth L P A H t ht else 0

theorem complexFibreFrozenResidualOperatorTotal_eq (t : ℝ) (ht : 0 < t) :
    complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t =
      complexFibreFrozenResidualOperator C σ hSmooth L P A H t ht := dif_pos ht

theorem complexFibreFrozenResidualOperatorTotal_apply (t : ℝ)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t f =
      complexFibreFiniteChartSynthesis C σ hSmooth L P A H
        (fun j => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j t
          (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f j)) := by
  classical
  rw [complexFibreFiniteChartSynthesis_apply]
  by_cases ht : 0 < t
  · rw [complexFibreFrozenResidualOperatorTotal_eq C σ hSmooth L P A H t ht]
    change complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) = _
    rw [complexFibreFrozenResidualFromArray_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [complexFibreLocalFrozenResidualFamily_eq C σ hSmooth L P A H j t ht]
    rfl
  · simp only [complexFibreFrozenResidualOperatorTotal, dif_neg ht, ContinuousLinearMap.zero_apply,
      complexFibreLocalFrozenResidualFamily, chartCompactResidualSchurFamily, map_zero,
      Finset.sum_const_zero]

theorem complexFibreFrozenResidualOperatorTotal_continuousAt
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H s f) t := by
  simp_rw [complexFibreFrozenResidualOperatorTotal_apply]
  apply (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro j
  exact chartCompactResidualSchurFamily_continuousAt _ _ _ _ _ _ _ _ _
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f j) ht

theorem complexFibreFrozenResidualOperatorTotal_aestronglyMeasurable
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) (T : ℝ) :
    AEStronglyMeasurable (fun t => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t f)
      (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun t => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t f)
      (Ioo 0 T) := fun t ht =>
    (complexFibreFrozenResidualOperatorTotal_continuousAt C σ hSmooth L P A H f ht.1).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

theorem complexFibreFrozenResidualOperatorTotal_norm_le {t : ℝ} (ht : 0 < t) :
    ‖complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t‖ ≤
      complexFibreFrozenResidualConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t) := by
  rw [complexFibreFrozenResidualOperatorTotal_eq C σ hSmooth L P A H t ht]
  exact complexFibreFrozenResidualOperator_norm_le C σ hSmooth L P A H t ht

theorem complexFibreFrozenResidualOperatorTotal_integrableOn
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t f)
      (Ioo 0 T) := by
  have hp : IntegrableOn (fun t : ℝ => 1 + (Real.sqrt t)⁻¹) (Ioo 0 T) :=
    (integrable_const 1).add (integrableOn_chartHeatTime_inv_sqrt hT)
  apply ((hp.const_mul (complexFibreFrozenResidualConstant C σ hSmooth L P A H)).mul_const ‖f‖).mono'
    (complexFibreFrozenResidualOperatorTotal_aestronglyMeasurable C σ hSmooth L P A H f T)
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => by
    simpa only [one_div] using
      ((complexFibreFrozenResidualOperatorTotal C σ hSmooth L P A H t).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right
          (complexFibreFrozenResidualOperatorTotal_norm_le C σ hSmooth L P A H ht.1) (norm_nonneg f)))

end ArithCoh.Archimedean
