module

public import RequestProject.Archimedean.ComplexFibreFiniteChartSynthesis
public import RequestProject.Archimedean.ComplexFibreFrozenArrayKernel
public import RequestProject.Archimedean.ChartCompactResidualSchur

/-! The literal weighted residual on the original line L2 completion and
on its genuine finite chart array. Every bound comes from the actual local
Schur constant and the constructed receiving maps. The larger receiving
cutoff introduces no additional ψ factor on the residual columns. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualOperatorPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreFrozenResidualSourceCutoff_norm_le (j : P.frames) (y : ℂ) :
    ‖postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j) y‖ ≤ 1 := by
  rw [postcompComplex_norm]
  exact complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j y

def complexFibreLocalFrozenResidualConstant (j : P.frames) : ℝ :=
  chartCompactResidualSchurConstant (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibreFrozenResidualSourceCutoff_norm_le C σ hSmooth L P j)

theorem complexFibreLocalFrozenResidualConstant_pos (j : P.frames) :
    0 < complexFibreLocalFrozenResidualConstant C σ hSmooth L P A H j :=
  chartCompactResidualSchurConstant_pos _ _ _ _ _ _ _ _ _

def complexFibreLocalFrozenResidualOperator (j : P.frames) (t : ℝ) (ht : 0 < t) :
    ChartL2 →L[ℂ] ChartL2 :=
  chartCompactResidualOperator (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibreFrozenResidualSourceCutoff_norm_le C σ hSmooth L P j) t ht

theorem complexFibreLocalFrozenResidualOperator_norm_le (j : P.frames) (t : ℝ) (ht : 0 < t) :
    ‖complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht‖ ≤
      complexFibreLocalFrozenResidualConstant C σ hSmooth L P A H j * (1 + 1 / Real.sqrt t) :=
  chartCompactResidualOperator_norm_le _ _ _ _ _ _ _ _ _ t ht

theorem complexFibreLocalFrozenResidualOperator_ae_eq_integral (j : P.frames)
    (t : ℝ) (ht : 0 < t) (u : ChartL2) :
    (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht u : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j t x y * u y :=
  chartCompactResidualOperator_ae_eq_integral _ _ _ _ _ _ _ _ _ t ht u

def complexFibreFrozenResidualReceivingMap (j : P.frames) :
    ChartL2 →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)

def complexFibreFrozenResidualFromArray (t : ℝ) (ht : 0 < t) :
    (P.frames → ChartL2) →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  ∑ j : P.frames, (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j).comp
    ((complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht).comp
      (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2))

theorem complexFibreFrozenResidualFromArray_apply (t : ℝ) (ht : 0 < t) (u : P.frames → ChartL2) :
    complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht u =
      ∑ j : P.frames, complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht (u j)) := by
  classical
  simp only [complexFibreFrozenResidualFromArray, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

def complexFibreFrozenResidualOperator (t : ℝ) (ht : 0 < t) :
    ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  (complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht).comp
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)

def complexFibreFrozenResidualChartOperator (t : ℝ) (ht : 0 < t) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).comp
    (complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht)

theorem complexFibreFrozenResidualChartOperator_coordinates (t : ℝ) (ht : 0 < t)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreFrozenResidualOperator C σ hSmooth L P A H t ht f) := rfl

theorem complexFibreFrozenChartProjection_residual (t : ℝ) (ht : 0 < t) (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection C σ hSmooth L P A H
      (complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht u) =
      complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht u :=
  complexFibreFrozenChartProjection_coordinates C σ hSmooth L P A H
    (complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht u)

def complexFibreFrozenResidualArrayConstant : ℝ :=
  ∑ j : P.frames, ‖complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j‖ *
    complexFibreLocalFrozenResidualConstant C σ hSmooth L P A H j

theorem complexFibreFrozenResidualArrayConstant_nonneg :
    0 ≤ complexFibreFrozenResidualArrayConstant C σ hSmooth L P A H :=
  Finset.sum_nonneg (fun j _ => mul_nonneg
    (norm_nonneg (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j))
    (complexFibreLocalFrozenResidualConstant_pos C σ hSmooth L P A H j).le)

theorem complexFibreFrozenResidualFromArray_norm_le (t : ℝ) (ht : 0 < t) :
    ‖complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht‖ ≤
      complexFibreFrozenResidualArrayConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t) := by
  classical
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (complexFibreFrozenResidualArrayConstant_nonneg C σ hSmooth L P A H) hp)
  intro u
  rw [complexFibreFrozenResidualFromArray_apply]
  calc
    _ ≤ ∑ j : P.frames, ‖complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht (u j))‖ := norm_sum_le _ _
    _ ≤ ∑ j : P.frames, (‖complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j‖ *
        complexFibreLocalFrozenResidualConstant C σ hSmooth L P A H j) *
          (1 + 1 / Real.sqrt t) * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      have he := (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht).le_opNorm (u j)
      have heb := he.trans (mul_le_mul
        (complexFibreLocalFrozenResidualOperator_norm_le C σ hSmooth L P A H j t ht)
        (norm_le_pi_norm u j) (norm_nonneg _) (mul_nonneg
          (complexFibreLocalFrozenResidualConstant_pos C σ hSmooth L P A H j).le hp))
      calc
        _ ≤ ‖complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j‖ *
            ‖complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht (u j)‖ :=
          (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j).le_opNorm _
        _ ≤ ‖complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j‖ *
            ((complexFibreLocalFrozenResidualConstant C σ hSmooth L P A H j *
              (1 + 1 / Real.sqrt t)) * ‖u‖) := mul_le_mul_of_nonneg_left heb
          (norm_nonneg (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j))
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl

def complexFibreFrozenResidualConstant : ℝ :=
  complexFibreFrozenResidualArrayConstant C σ hSmooth L P A H *
    ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖ + 1

theorem complexFibreFrozenResidualConstant_pos :
    0 < complexFibreFrozenResidualConstant C σ hSmooth L P A H := by
  have hn := complexFibreFrozenResidualArrayConstant_nonneg C σ hSmooth L P A H
  unfold complexFibreFrozenResidualConstant
  positivity

theorem complexFibreFrozenResidualOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖complexFibreFrozenResidualOperator C σ hSmooth L P A H t ht‖ ≤
      complexFibreFrozenResidualConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t) := by
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  calc
    _ ≤ ‖complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht‖ *
        ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (complexFibreFrozenResidualArrayConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t)) *
        ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖ :=
      mul_le_mul_of_nonneg_right (complexFibreFrozenResidualFromArray_norm_le C σ hSmooth L P A H t ht)
        (norm_nonneg (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H))
    _ ≤ _ := by unfold complexFibreFrozenResidualConstant; nlinarith

theorem complexFibreFrozenResidualChartOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht‖ ≤
      complexFibreFrozenResidualConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t) := by
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  calc
    _ ≤ ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖ *
        ‖complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H‖ *
        (complexFibreFrozenResidualArrayConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left (complexFibreFrozenResidualFromArray_norm_le C σ hSmooth L P A H t ht)
        (norm_nonneg (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H))
    _ ≤ _ := by unfold complexFibreFrozenResidualConstant; nlinarith

theorem complexFibreFrozenResidualOperator_norm_le_halfPower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖complexFibreFrozenResidualOperator C σ hSmooth L P A H t ht‖ ≤
      2 * complexFibreFrozenResidualConstant C σ hSmooth L P A H / Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hs).mpr (by simpa using (Real.sqrt_le_one).mpr ht1)
  calc
    _ ≤ complexFibreFrozenResidualConstant C σ hSmooth L P A H * (1 + 1 / Real.sqrt t) :=
      complexFibreFrozenResidualOperator_norm_le C σ hSmooth L P A H t ht
    _ ≤ complexFibreFrozenResidualConstant C σ hSmooth L P A H *
        (1 / Real.sqrt t + 1 / Real.sqrt t) := mul_le_mul_of_nonneg_left (add_le_add hi le_rfl)
      (complexFibreFrozenResidualConstant_pos C σ hSmooth L P A H).le
    _ = _ := by ring

end ArithCoh.Archimedean
