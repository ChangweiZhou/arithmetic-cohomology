module

public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteChartSynthesis
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenChartMultiplier
public import RequestProject.Archimedean.ChartSourceFrozenHeatSchur

/-! The actual source-frozen parametrix on the original integrated line L2.
The local target is ψ² and the local source is ψ. Receiving uses the larger
cutoff ζ through the genuine finite synthesis map. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)

def complexFibreLocalFrozenHeatConstant (j : P.frames) : ℝ :=
  chartSourceFrozenSchurConstant (A.weight j.val) (A.smooth j.val) (A.positive j.val)
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibrePartitionTargetCutoff 𝔛 P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j)

theorem complexFibreLocalFrozenHeatConstant_pos (j : P.frames) :
    0 < complexFibreLocalFrozenHeatConstant 𝔛 P A j :=
  chartSourceFrozenSchurConstant_pos _ _ _ _ _ _ _

def complexFibreLocalFrozenHeatOperator (j : P.frames) (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val) (A.positive j.val)
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibrePartitionTargetCutoff 𝔛 P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j) t

theorem complexFibreLocalFrozenHeatOperator_norm_le (j : P.frames) (t : ℝ) :
    ‖complexFibreLocalFrozenHeatOperator 𝔛 P A j t‖ ≤
      complexFibreLocalFrozenHeatConstant 𝔛 P A j := by
  by_cases ht : 0 < t
  · change ‖chartSourceFrozenOperatorTotal _ _ _ _ _ _ _ t‖ ≤ _
    rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ ht]
    exact chartSourceFrozenOperator_norm_le _ _ _ _ _ _ _ t ht
  · change ‖chartSourceFrozenOperatorTotal _ _ _ _ _ _ _ t‖ ≤ _
    simp only [chartSourceFrozenOperatorTotal, dif_neg ht, norm_zero]
    exact (complexFibreLocalFrozenHeatConstant_pos 𝔛 P A j).le

def complexFibreFrozenChartDiagonal (t : ℝ) : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  ContinuousLinearMap.pi (fun j => (complexFibreLocalFrozenHeatOperator 𝔛 P A j t).comp
    (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2))

@[simp] theorem complexFibreFrozenChartDiagonal_apply (t : ℝ) (u : P.frames → ChartL2) (j : P.frames) :
    complexFibreFrozenChartDiagonal 𝔛 P A t u j =
      complexFibreLocalFrozenHeatOperator 𝔛 P A j t (u j) := rfl

theorem complexFibreFrozenChartDiagonal_norm_le (t : ℝ) :
    ‖complexFibreFrozenChartDiagonal 𝔛 P A t‖ ≤
      ∑ j : P.frames, complexFibreLocalFrozenHeatConstant 𝔛 P A j := by
  classical
  have hB : 0 ≤ ∑ j : P.frames, complexFibreLocalFrozenHeatConstant 𝔛 P A j :=
    Finset.sum_nonneg (fun j _ => (complexFibreLocalFrozenHeatConstant_pos 𝔛 P A j).le)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr
  intro j
  change ‖complexFibreLocalFrozenHeatOperator 𝔛 P A j t (u j)‖ ≤ _
  calc
    _ ≤ ‖complexFibreLocalFrozenHeatOperator 𝔛 P A j t‖ * ‖u j‖ :=
      (complexFibreLocalFrozenHeatOperator 𝔛 P A j t).le_opNorm _
    _ ≤ complexFibreLocalFrozenHeatConstant 𝔛 P A j * ‖u‖ :=
      mul_le_mul (complexFibreLocalFrozenHeatOperator_norm_le 𝔛 P A j t)
        (norm_le_pi_norm u j) (norm_nonneg _)
        (complexFibreLocalFrozenHeatConstant_pos 𝔛 P A j).le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum
        (fun k _ => (complexFibreLocalFrozenHeatConstant_pos 𝔛 P A k).le)
        (Finset.mem_univ j)) (norm_nonneg _)

variable (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreFrozenHeatParametrix (t : ℝ) :
    ComplexFibreLineL2 𝔛 P A H →L[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  (complexFibreFiniteChartSynthesis 𝔛 P A H).comp
    ((complexFibreFrozenChartDiagonal 𝔛 P A t).comp
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H))

def complexFibreFrozenChartKernelOperator (t : ℝ) : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreLineL2FiniteCoordinates 𝔛 P A H).comp
    ((complexFibreFiniteChartSynthesis 𝔛 P A H).comp
      (complexFibreFrozenChartDiagonal 𝔛 P A t))

theorem complexFibreFrozenChartKernelOperator_coordinates (t : ℝ)
    (f : ComplexFibreLineL2 𝔛 P A H) :
    complexFibreFrozenChartKernelOperator 𝔛 P A H t
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreFrozenHeatParametrix 𝔛 P A H t f) := rfl

theorem complexFibreFrozenChartProjection_kernel (t : ℝ) (u : P.frames → ChartL2) :
    complexFibreFrozenChartProjection 𝔛 P A H
      (complexFibreFrozenChartKernelOperator 𝔛 P A H t u) =
      complexFibreFrozenChartKernelOperator 𝔛 P A H t u :=
  complexFibreFrozenChartProjection_coordinates 𝔛 P A H
    (complexFibreFiniteChartSynthesis 𝔛 P A H
      (complexFibreFrozenChartDiagonal 𝔛 P A t u))

def complexFibreFrozenHeatParametrixBound : ℝ :=
  ‖complexFibreFiniteChartSynthesis 𝔛 P A H‖ *
    (∑ j : P.frames, complexFibreLocalFrozenHeatConstant 𝔛 P A j) *
      ‖complexFibreLineL2FiniteCoordinates 𝔛 P A H‖

theorem complexFibreFrozenHeatParametrix_norm_le (t : ℝ) :
    ‖complexFibreFrozenHeatParametrix 𝔛 P A H t‖ ≤
      complexFibreFrozenHeatParametrixBound 𝔛 P A H := by
  let R := complexFibreFiniteChartSynthesis 𝔛 P A H
  let D := complexFibreFrozenChartDiagonal 𝔛 P A t
  let C₀ := complexFibreLineL2FiniteCoordinates 𝔛 P A H
  calc
    _ ≤ ‖R‖ * ‖D.comp C₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖D‖ * ‖C₀‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg R)
    _ ≤ ‖R‖ * ((∑ j : P.frames, complexFibreLocalFrozenHeatConstant 𝔛 P A j) * ‖C₀‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (complexFibreFrozenChartDiagonal_norm_le 𝔛 P A t) (norm_nonneg C₀)) (norm_nonneg R)
    _ = _ := by unfold complexFibreFrozenHeatParametrixBound; dsimp [R, C₀]; ring

end ArithCoh.Archimedean.AtlasPort