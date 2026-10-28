module

public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteChartSynthesis
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayKernel
public import RequestProject.Archimedean.ChartCompactResidualSchur

/-! The literal weighted residual on the original line L2 completion and
on its genuine finite chart array. Every bound comes from the actual local
Schur constant and the constructed receiving maps. The larger receiving
cutoff introduces no additional ψ factor on the residual columns. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreFrozenResidualSourceCutoff_norm_le (j : P.frames) (y : ℂ) :
    ‖postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j) y‖ ≤ 1 := by
  rw [postcompComplex_norm]
  exact complexFibrePartitionTargetCutoff_norm_le 𝔛 P j y

def complexFibreLocalFrozenResidualConstant (j : P.frames) : ℝ :=
  chartCompactResidualSchurConstant (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibreFrozenResidualSourceCutoff_norm_le 𝔛 P j)

theorem complexFibreLocalFrozenResidualConstant_pos (j : P.frames) :
    0 < complexFibreLocalFrozenResidualConstant 𝔛 P A H j :=
  chartCompactResidualSchurConstant_pos _ _ _ _ _ _ _ _ _

def complexFibreLocalFrozenResidualOperator (j : P.frames) (t : ℝ) (ht : 0 < t) :
    ChartL2 →L[ℂ] ChartL2 :=
  chartCompactResidualOperator (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibreFrozenResidualSourceCutoff_norm_le 𝔛 P j) t ht

theorem complexFibreLocalFrozenResidualOperator_norm_le (j : P.frames) (t : ℝ) (ht : 0 < t) :
    ‖complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht‖ ≤
      complexFibreLocalFrozenResidualConstant 𝔛 P A H j * (1 + 1 / Real.sqrt t) :=
  chartCompactResidualOperator_norm_le _ _ _ _ _ _ _ _ _ t ht

theorem complexFibreLocalFrozenResidualOperator_ae_eq_integral (j : P.frames)
    (t : ℝ) (ht : 0 < t) (u : ChartL2) :
    (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht u : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j t x y * u y :=
  chartCompactResidualOperator_ae_eq_integral _ _ _ _ _ _ _ _ _ t ht u

def complexFibreFrozenResidualReceivingMap (j : P.frames) :
    ChartL2 →L[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  complexFibreGlobalChartL2Lift 𝔛 P A H j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j)

def complexFibreFrozenResidualFromArray (t : ℝ) (ht : 0 < t) :
    (P.frames → ChartL2) →L[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  ∑ j : P.frames, (complexFibreFrozenResidualReceivingMap 𝔛 P A H j).comp
    ((complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht).comp
      (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2))

theorem complexFibreFrozenResidualFromArray_apply (t : ℝ) (ht : 0 < t) (u : P.frames → ChartL2) :
    complexFibreFrozenResidualFromArray 𝔛 P A H t ht u =
      ∑ j : P.frames, complexFibreFrozenResidualReceivingMap 𝔛 P A H j
        (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht (u j)) := by
  classical
  simp only [complexFibreFrozenResidualFromArray, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

def complexFibreFrozenResidualOperator (t : ℝ) (ht : 0 < t) :
    ComplexFibreLineL2 𝔛 P A H →L[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  (complexFibreFrozenResidualFromArray 𝔛 P A H t ht).comp
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H)

def complexFibreFrozenResidualChartOperator (t : ℝ) (ht : 0 < t) :
    (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreLineL2FiniteCoordinates 𝔛 P A H).comp
    (complexFibreFrozenResidualFromArray 𝔛 P A H t ht)

theorem complexFibreFrozenResidualChartOperator_coordinates (t : ℝ) (ht : 0 < t)
    (f : ComplexFibreLineL2 𝔛 P A H) :
    complexFibreFrozenResidualChartOperator 𝔛 P A H t ht
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreFrozenResidualOperator 𝔛 P A H t ht f) := rfl

theorem complexFibreFrozenChartProjection_residual (t : ℝ) (ht : 0 < t) (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection 𝔛 P A H
      (complexFibreFrozenResidualChartOperator 𝔛 P A H t ht u) =
      complexFibreFrozenResidualChartOperator 𝔛 P A H t ht u :=
  complexFibreFrozenChartProjection_coordinates 𝔛 P A H
    (complexFibreFrozenResidualFromArray 𝔛 P A H t ht u)

def complexFibreFrozenResidualArrayConstant : ℝ :=
  ∑ j : P.frames, ‖complexFibreFrozenResidualReceivingMap 𝔛 P A H j‖ *
    complexFibreLocalFrozenResidualConstant 𝔛 P A H j

theorem complexFibreFrozenResidualArrayConstant_nonneg :
    0 ≤ complexFibreFrozenResidualArrayConstant 𝔛 P A H :=
  Finset.sum_nonneg (fun j _ => mul_nonneg
    (norm_nonneg (complexFibreFrozenResidualReceivingMap 𝔛 P A H j))
    (complexFibreLocalFrozenResidualConstant_pos 𝔛 P A H j).le)

theorem complexFibreFrozenResidualFromArray_norm_le (t : ℝ) (ht : 0 < t) :
    ‖complexFibreFrozenResidualFromArray 𝔛 P A H t ht‖ ≤
      complexFibreFrozenResidualArrayConstant 𝔛 P A H * (1 + 1 / Real.sqrt t) := by
  classical
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (complexFibreFrozenResidualArrayConstant_nonneg 𝔛 P A H) hp)
  intro u
  rw [complexFibreFrozenResidualFromArray_apply]
  calc
    _ ≤ ∑ j : P.frames, ‖complexFibreFrozenResidualReceivingMap 𝔛 P A H j
        (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht (u j))‖ := norm_sum_le _ _
    _ ≤ ∑ j : P.frames, (‖complexFibreFrozenResidualReceivingMap 𝔛 P A H j‖ *
        complexFibreLocalFrozenResidualConstant 𝔛 P A H j) *
          (1 + 1 / Real.sqrt t) * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      have he := (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht).le_opNorm (u j)
      have heb := he.trans (mul_le_mul
        (complexFibreLocalFrozenResidualOperator_norm_le 𝔛 P A H j t ht)
        (norm_le_pi_norm u j) (norm_nonneg _) (mul_nonneg
          (complexFibreLocalFrozenResidualConstant_pos 𝔛 P A H j).le hp))
      calc
        _ ≤ ‖complexFibreFrozenResidualReceivingMap 𝔛 P A H j‖ *
            ‖complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht (u j)‖ :=
          (complexFibreFrozenResidualReceivingMap 𝔛 P A H j).le_opNorm _
        _ ≤ ‖complexFibreFrozenResidualReceivingMap 𝔛 P A H j‖ *
            ((complexFibreLocalFrozenResidualConstant 𝔛 P A H j *
              (1 + 1 / Real.sqrt t)) * ‖u‖) := mul_le_mul_of_nonneg_left heb
          (norm_nonneg (complexFibreFrozenResidualReceivingMap 𝔛 P A H j))
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; rfl

def complexFibreFrozenResidualConstant : ℝ :=
  complexFibreFrozenResidualArrayConstant 𝔛 P A H *
    ‖complexFibreLineL2FiniteCoordinates 𝔛 P A H‖ + 1

theorem complexFibreFrozenResidualConstant_pos :
    0 < complexFibreFrozenResidualConstant 𝔛 P A H := by
  have hn := complexFibreFrozenResidualArrayConstant_nonneg 𝔛 P A H
  unfold complexFibreFrozenResidualConstant
  positivity

theorem complexFibreFrozenResidualOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖complexFibreFrozenResidualOperator 𝔛 P A H t ht‖ ≤
      complexFibreFrozenResidualConstant 𝔛 P A H * (1 + 1 / Real.sqrt t) := by
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  calc
    _ ≤ ‖complexFibreFrozenResidualFromArray 𝔛 P A H t ht‖ *
        ‖complexFibreLineL2FiniteCoordinates 𝔛 P A H‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (complexFibreFrozenResidualArrayConstant 𝔛 P A H * (1 + 1 / Real.sqrt t)) *
        ‖complexFibreLineL2FiniteCoordinates 𝔛 P A H‖ :=
      mul_le_mul_of_nonneg_right (complexFibreFrozenResidualFromArray_norm_le 𝔛 P A H t ht)
        (norm_nonneg (complexFibreLineL2FiniteCoordinates 𝔛 P A H))
    _ ≤ _ := by unfold complexFibreFrozenResidualConstant; nlinarith

theorem complexFibreFrozenResidualChartOperator_norm_le (t : ℝ) (ht : 0 < t) :
    ‖complexFibreFrozenResidualChartOperator 𝔛 P A H t ht‖ ≤
      complexFibreFrozenResidualConstant 𝔛 P A H * (1 + 1 / Real.sqrt t) := by
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  calc
    _ ≤ ‖complexFibreLineL2FiniteCoordinates 𝔛 P A H‖ *
        ‖complexFibreFrozenResidualFromArray 𝔛 P A H t ht‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖complexFibreLineL2FiniteCoordinates 𝔛 P A H‖ *
        (complexFibreFrozenResidualArrayConstant 𝔛 P A H * (1 + 1 / Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left (complexFibreFrozenResidualFromArray_norm_le 𝔛 P A H t ht)
        (norm_nonneg (complexFibreLineL2FiniteCoordinates 𝔛 P A H))
    _ ≤ _ := by unfold complexFibreFrozenResidualConstant; nlinarith

theorem complexFibreFrozenResidualOperator_norm_le_halfPower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖complexFibreFrozenResidualOperator 𝔛 P A H t ht‖ ≤
      2 * complexFibreFrozenResidualConstant 𝔛 P A H / Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hs).mpr (by simpa using (Real.sqrt_le_one).mpr ht1)
  calc
    _ ≤ complexFibreFrozenResidualConstant 𝔛 P A H * (1 + 1 / Real.sqrt t) :=
      complexFibreFrozenResidualOperator_norm_le 𝔛 P A H t ht
    _ ≤ complexFibreFrozenResidualConstant 𝔛 P A H *
        (1 / Real.sqrt t + 1 / Real.sqrt t) := mul_le_mul_of_nonneg_left (add_le_add hi le_rfl)
      (complexFibreFrozenResidualConstant_pos 𝔛 P A H).le
    _ = _ := by ring

end ArithCoh.Archimedean.AtlasPort