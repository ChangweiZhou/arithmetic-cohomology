module

public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrix
public import RequestProject.Archimedean.ComplexFibreFrozenResidualOperator
public import RequestProject.Archimedean.ChartSourceFrozenSchurColumns
public import RequestProject.Archimedean.ChartCompactResidualColumns

/-! Genuine local compact columns and their literal receiving coordinates.
Both Q0 and E0 use the original ψ² target and ψ source; the larger receiving
cutoff cancels on their proved support before coordinate transport. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenReceivingColumnsPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreFrozenHeatTestColumn (j : P.frames) (t : ℝ) (y : ℂ) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ) :=
  chartSourceFrozenHeatColumn (A.weight j.val) (H.weight j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) t y

def complexFibreFrozenResidualTestColumn (j : P.frames) (t : ℝ) (y : ℂ) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ) :=
  chartSourceFrozenResidualTest (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j)))
    (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) t y

theorem complexFibreFrozenHeatTestColumn_support (j : P.frames) (t : ℝ) (y : ℂ) :
    tsupport (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) :=
  (chartSourceFrozenHeatColumn_support _ _ _ _ t y).trans (postcompComplex_square_support _)

theorem complexFibreFrozenResidualTestColumn_support (j : P.frames) {t : ℝ} (ht : 0 < t) (y : ℂ) :
    tsupport (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j) :=
  (chartSourceFrozenResidualTest_support _ _ _ _ _ _ _ _ ht y).trans (postcompComplex_square_support _)

theorem complexFibreFrozenHeatTestColumn_apply (j : P.frames) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y x =
      complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j t x y := by
  rw [complexFibreFrozenHeatTestColumn, chartSourceFrozenHeatColumn_apply _ _
    (A.positive j.val) (H.positive j.val)]
  simp only [complexFibreFrozenLocalPlaneKernel, if_pos ht, chartSourceFrozenHeatKernel,
    postcompComplex_apply, Complex.ofReal_mul]
  ring

theorem complexFibreFrozenResidualTestColumn_apply (j : P.frames) {t : ℝ} (ht : 0 < t) (x y : ℂ) :
    complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y x =
      complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j t x y := by
  rw [complexFibreFrozenResidualTestColumn, chartSourceFrozenResidualTest_apply _ _ _ _ _ _ _ _ ht]
  exact (chartCompactResidualKernel_pos _ _ _ _ _ _ _ _ ht x y).symm

theorem complexFibreFrozenHeatColumn_integrable (j : P.frames) {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartTestL2 (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y)) :=
  chartSourceFrozen_integrable_columns (A.weight j.val) (H.weight j.val) (A.smooth j.val)
    (A.positive j.val) (H.positive j.val) _ _ ht u

theorem complexFibreFrozenResidualColumn_integrable (j : P.frames) {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartTestL2 (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y)) :=
  chartCompactResidual_integrable_columns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) _ _ ht u

theorem complexFibreLocalFrozenHeatOperator_eq_integral_columns (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t u =
      ∫ y : ℂ, u y • chartTestL2 (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y) := by
  change chartSourceFrozenOperatorTotal _ _ _ _ _ _ _ t u = _
  rw [chartSourceFrozenOperatorTotal_pos _ _ _ _ _ _ _ ht]
  exact chartSourceFrozenOperator_eq_integral_columns (A.weight j.val) (H.weight j.val) (A.smooth j.val)
    (A.positive j.val) (H.positive j.val) _ _ _ _ ht u

theorem complexFibreLocalFrozenResidualOperator_eq_integral_columns (j : P.frames)
    {t : ℝ} (ht : 0 < t) (u : ChartL2) :
    complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht u =
      ∫ y : ℂ, u y • chartTestL2 (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y) :=
  chartCompactResidualOperator_eq_integral_columns (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) _ _ _ ht u

theorem complexFibreFrozenHeatColumn_receiving_ae (i j : P.frames) {t : ℝ} (ht : 0 < t) (y : ℂ) :
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (chartTestL2 (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y))) i : ℂ → ℂ)
      =ᵐ[volume] fun x => complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y := by
  apply (complexFibreLineL2FiniteCoordinates_receivingColumn_ae C σ hSmooth L P A H i j _
    (complexFibreFrozenHeatTestColumn_support C σ hSmooth L P A H j t y)).trans
  exact Eventually.of_forall (fun x => by
    simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport]
    split_ifs with hx
    · rw [complexFibreFrozenHeatTestColumn_apply C σ hSmooth L P A H j ht]
    · rfl)

theorem complexFibreFrozenResidualColumn_receiving_ae (i j : P.frames) {t : ℝ} (ht : 0 < t) (y : ℂ) :
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (chartTestL2 (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y))) i : ℂ → ℂ)
      =ᵐ[volume] fun x => complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y := by
  apply (complexFibreLineL2FiniteCoordinates_receivingColumn_ae C σ hSmooth L P A H i j _
    (complexFibreFrozenResidualTestColumn_support C σ hSmooth L P A H j ht y)).trans
  exact Eventually.of_forall (fun x => by
    simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport]
    split_ifs with hx
    · rw [complexFibreFrozenResidualTestColumn_apply C σ hSmooth L P A H j ht]
    · rfl)

end ArithCoh.Archimedean
