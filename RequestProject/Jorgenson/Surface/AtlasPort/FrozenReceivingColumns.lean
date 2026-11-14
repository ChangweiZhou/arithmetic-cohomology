module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrix
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualOperator
public import RequestProject.Archimedean.ChartSourceFrozenSchurColumns
public import RequestProject.Archimedean.ChartCompactResidualColumns

/-! Genuine local compact columns and their literal receiving coordinates.
Both Q0 and E0 use the original ψ² target and ψ source; the larger receiving
cutoff cancels on their proved support before coordinate transport. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreFrozenHeatTestColumn (j : P.frames) (t : ℝ) (y : ℂ) :
    𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ) :=
  chartSourceFrozenHeatColumn (A.weight j.val) (H.weight j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j)) t y

def complexFibreFrozenResidualTestColumn (j : P.frames) (t : ℝ) (y : ℂ) :
    𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ) :=
  chartSourceFrozenResidualTest (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j)) t y

theorem complexFibreFrozenHeatTestColumn_support (j : P.frames) (t : ℝ) (y : ℂ) :
    tsupport (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y) ⊆
      tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) :=
  (chartSourceFrozenHeatColumn_support _ _ _ _ t y).trans (postcompComplex_square_support _)

theorem complexFibreFrozenResidualTestColumn_support (j : P.frames) {t : ℝ} (ht : 0 < t) (y : ℂ) :
    tsupport (complexFibreFrozenResidualTestColumn 𝔛 P A H j t y) ⊆
      tsupport (complexFibrePartitionTargetCutoff 𝔛 P j) :=
  (chartSourceFrozenResidualTest_support _ _ _ _ _ _ _ _ ht y).trans (postcompComplex_square_support _)

theorem complexFibreFrozenHeatTestColumn_apply (j : P.frames) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    complexFibreFrozenHeatTestColumn 𝔛 P A H j t y x =
      complexFibreFrozenLocalPlaneKernel 𝔛 P A j t x y := by
  rw [complexFibreFrozenHeatTestColumn, chartSourceFrozenHeatColumn_apply _ _
    (A.positive j.val) (H.positive j.val)]
  simp only [complexFibreFrozenLocalPlaneKernel, if_pos ht, chartSourceFrozenHeatKernel,
    postcompComplex_apply, Complex.ofReal_mul]
  ring

theorem complexFibreFrozenResidualTestColumn_apply (j : P.frames) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    complexFibreFrozenResidualTestColumn 𝔛 P A H j t y x =
      complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j t x y := by
  rw [complexFibreFrozenResidualTestColumn, chartSourceFrozenResidualTest_apply _ _ _ _ _ _ _ _ ht]
  exact (chartCompactResidualKernel_pos _ _ _ _ _ _ _ _ ht x y).symm

theorem complexFibreFrozenHeatColumn_integrable (j : P.frames) {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartTestL2 (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y)) :=
  chartSourceFrozen_integrable_columns (A.weight j.val) (H.weight j.val) (A.smooth j.val)
    (A.positive j.val) (H.positive j.val) _ _ ht u

theorem complexFibreFrozenResidualColumn_integrable (j : P.frames) {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartTestL2 (complexFibreFrozenResidualTestColumn 𝔛 P A H j t y)) :=
  chartCompactResidual_integrable_columns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) _ _ ht u

theorem complexFibreLocalFrozenHeatOperator_eq_integral_columns (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    complexFibreLocalFrozenHeatOperator 𝔛 P A j t u =
      ∫ y : ℂ, u y • chartTestL2 (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y) := by
  change chartSourceFrozenOperatorTotal _ _ _ _ _ _ _ t u = _
  rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ ht]
  exact chartSourceFrozenOperator_eq_integral_columns (A.weight j.val) (H.weight j.val) (A.smooth j.val)
    (A.positive j.val) (H.positive j.val) _ _ _ _ ht u

theorem complexFibreLocalFrozenResidualOperator_eq_integral_columns (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht u =
      ∫ y : ℂ, u y • chartTestL2 (complexFibreFrozenResidualTestColumn 𝔛 P A H j t y) :=
  chartCompactResidualOperator_eq_integral_columns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) _ _ _ ht u

theorem complexFibreFrozenHeatColumn_receiving_ae (i j : P.frames) {t : ℝ} (ht : 0 < t) (y : ℂ) :
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H
      (complexFibreFrozenResidualReceivingMap 𝔛 P A H j
        (chartTestL2 (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y))) i : ℂ → ℂ)
      =ᵐ[volume] fun x => complexFibreFrozenChartKernel 𝔛 P A i j t x y := by
  apply (complexFibreLineL2FiniteCoordinates_receivingColumn_ae 𝔛 P A H i j _
    (complexFibreFrozenHeatTestColumn_support 𝔛 P A H j t y)).trans
  exact Eventually.of_forall (fun x => by
    simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport]
    split_ifs with hx
    · rw [complexFibreFrozenHeatTestColumn_apply 𝔛 P A H j ht]
    · rfl)

theorem complexFibreFrozenResidualColumn_receiving_ae (i j : P.frames) {t : ℝ} (ht : 0 < t) (y : ℂ) :
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H
      (complexFibreFrozenResidualReceivingMap 𝔛 P A H j
        (chartTestL2 (complexFibreFrozenResidualTestColumn 𝔛 P A H j t y))) i : ℂ → ℂ)
      =ᵐ[volume] fun x => complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y := by
  apply (complexFibreLineL2FiniteCoordinates_receivingColumn_ae 𝔛 P A H i j _
    (complexFibreFrozenResidualTestColumn_support 𝔛 P A H j ht y)).trans
  exact Eventually.of_forall (fun x => by
    simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport]
    split_ifs with hx
    · rw [complexFibreFrozenResidualTestColumn_apply 𝔛 P A H j ht]
    · rfl)

end ArithCoh.Archimedean.AtlasPort