module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEntrySchur
public import RequestProject.Archimedean.ComplexFibreFrozenResidualSupport
public import RequestProject.Archimedean.ComplexFibreFrozenReceivingColumns
public import RequestProject.Archimedean.ChartCompactSchurReceiving
public import RequestProject.Archimedean.FiniteChartSchurMatrix

/-! Integration copy of the accepted genuine entry-operator and finite-matrix identification.
The individual-cutoff source helper has a distinct name from the common-support
helper, so this module composes with the actual residual-series continuity closure. The receiving
map is the larger-cutoff lift, and its column transport identity has already
been proved from the original frame and partition data. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

private theorem continuous_positive_kernel_slice (K : ℝ → ℂ → ℂ → ℂ)
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℂ => K p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) : Continuous (fun p : ℂ × ℂ => K t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show (t, p.1, p.2) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from ⟨ht, mem_univ _⟩))).comp
      (f := fun q : ℂ × ℂ => (t, q.1, q.2)) (x := p)
      (continuous_const.prodMk continuous_id).continuousAt

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenSchurMatricesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreFrozenReceivingCoordinate (i j : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.proj i : (P.frames → ChartL2) →L[ℂ] ChartL2).comp
    ((complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).comp
      (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j))

theorem complexFibreFrozenChartKernel_source_zero (i j : P.frames) (t : ℝ) (x : ℂ) {y : ℂ}
    (hy : y ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y = 0 := by
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenLocalPlaneKernel,
    chartSourceFrozenHeatKernel_source_zero _ _ _ t _ hy, Complex.ofReal_zero,
    ite_self, mul_zero]

theorem complexFibreFrozenResidualChartKernel_source_zero_of_notMem_cutoff (i j : P.frames) (t : ℝ) (x : ℂ) {y : ℂ}
    (hy : y ∉ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y = 0 := by
  have hc : y ∉ tsupport (postcompComplex (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :=
    fun h => hy (postcompComplex_support _ h)
  simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenResidualLocalPlaneKernel,
    chartCompactResidualKernel_source_zero _ _ _ _ _ _ _ _ t _ hc, mul_zero, ite_self]

theorem complexFibreFrozenChartEntrySchurKernel_operator (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (u : ChartL2) :
    (complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).operator u =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
          (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t u)) i := by
  let hE := (exists_complexFibreFrozenChartEntry_envelope C σ hSmooth L P A H i j).choose_spec.2
  apply compactSchur_operator_eq_receiving_columns
    (complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1)
    (complexFibreFrozenReceivingCoordinate C σ hSmooth L P A H i j)
    (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t)
    (fun y => chartTestL2 (complexFibreFrozenHeatTestColumn C σ hSmooth L P A H j t y))
    (complexFibreCutoffOverlapCompact C σ hSmooth L P i j)
    (tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j)
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j).hasCompactSupport
    (complexFibreFrozenHeatColumn_receiving_ae C σ hSmooth L P A H i j ht)
    (fun x y hx => complexFibreFrozenChartKernel_target_zero C σ hSmooth L P A i j t hx y)
    (fun x y hy => complexFibreFrozenChartKernel_source_zero C σ hSmooth L P A i j t x hy)
    (continuous_positive_kernel_slice _
      (continuousOn_complexFibreFrozenChartKernel C σ hSmooth L P A i j) ht)
    (B := complexFibreFrozenChartEntryConstant C σ hSmooth L P A H i j / t)
    (div_nonneg (complexFibreFrozenChartEntryConstant_pos C σ hSmooth L P A H i j).le ht.le)
    (hE.sup_bound t ht ht1) u
    (complexFibreFrozenHeatColumn_integrable C σ hSmooth L P A H j ht u)
    (complexFibreLocalFrozenHeatOperator_eq_integral_columns C σ hSmooth L P A H j ht u)

theorem complexFibreFrozenResidualChartEntrySchurKernel_operator (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (u : ChartL2) :
    (complexFibreFrozenResidualChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1).operator u =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
          (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht u)) i := by
  let hE := (exists_complexFibreFrozenResidualChartEntry_envelope C σ hSmooth L P A H i j).choose_spec.2
  apply compactSchur_operator_eq_receiving_columns
    (complexFibreFrozenResidualChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1)
    (complexFibreFrozenReceivingCoordinate C σ hSmooth L P A H i j)
    (complexFibreLocalFrozenResidualOperator C σ hSmooth L P A H j t ht)
    (fun y => chartTestL2 (complexFibreFrozenResidualTestColumn C σ hSmooth L P A H j t y))
    (complexFibreCutoffOverlapCompact C σ hSmooth L P i j)
    (tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibreCutoffOverlapCompact_isCompact C σ hSmooth L P i j)
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j).hasCompactSupport
    (complexFibreFrozenResidualColumn_receiving_ae C σ hSmooth L P A H i j ht)
    (fun x y hx => complexFibreFrozenResidualChartKernel_target_zero C σ hSmooth L P A H i j t hx y)
    (fun x y hy => complexFibreFrozenResidualChartKernel_source_zero_of_notMem_cutoff C σ hSmooth L P A H i j t x hy)
    (continuous_positive_kernel_slice _
      (continuousOn_complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j) ht)
    (B := (complexFibreFrozenResidualChartEntryConstant C σ hSmooth L P A H i j / Real.sqrt t) / t)
    (by apply div_nonneg _ ht.le; apply div_nonneg
          (complexFibreFrozenResidualChartEntryConstant_pos C σ hSmooth L P A H i j).le (Real.sqrt_nonneg _))
    (hE.sup_bound t ht ht1) u
    (complexFibreFrozenResidualColumn_integrable C σ hSmooth L P A H j ht u)
    (complexFibreLocalFrozenResidualOperator_eq_integral_columns C σ hSmooth L P A H j ht u)

theorem complexFibreFrozenResidualChartOperator_eq_schurMatrix (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht =
      finiteChartSchurMatrix (fun i j =>
        complexFibreFrozenResidualChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1) := by
  classical
  apply ContinuousLinearMap.ext
  intro u
  funext i
  rw [finiteChartSchurMatrix_apply]
  simp_rw [complexFibreFrozenResidualChartEntrySchurKernel_operator]
  change complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
    (complexFibreFrozenResidualFromArray C σ hSmooth L P A H t ht u) i = _
  rw [complexFibreFrozenResidualFromArray_apply, map_sum, Finset.sum_apply]

theorem complexFibreFrozenChartKernelOperator_eq_schurMatrix (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    complexFibreFrozenChartKernelOperator C σ hSmooth L P A H t =
      finiteChartSchurMatrix (fun i j =>
        complexFibreFrozenChartEntrySchurKernel C σ hSmooth L P A H i j t ht ht1) := by
  classical
  apply ContinuousLinearMap.ext
  intro u
  funext i
  rw [finiteChartSchurMatrix_apply]
  simp_rw [complexFibreFrozenChartEntrySchurKernel_operator]
  change complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
    (complexFibreFiniteChartSynthesis C σ hSmooth L P A H
      (complexFibreFrozenChartDiagonal C σ hSmooth L P A t u)) i = _
  rw [complexFibreFiniteChartSynthesis_apply, map_sum, Finset.sum_apply]
  rfl

theorem complexFibreFrozenChartKernelOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (u : P.frames → ChartL2) (i : P.frames) :
    (complexFibreFrozenChartKernelOperator C σ hSmooth L P A H t u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y * u j y := by
  rw [complexFibreFrozenChartKernelOperator_eq_schurMatrix C σ hSmooth L P A H t ht ht1]
  exact finiteChartSchurMatrix_ae_eq_integral _ u i

theorem complexFibreFrozenResidualChartOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (u : P.frames → ChartL2) (i : P.frames) :
    (complexFibreFrozenResidualChartOperator C σ hSmooth L P A H t ht u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y * u j y := by
  rw [complexFibreFrozenResidualChartOperator_eq_schurMatrix C σ hSmooth L P A H t ht ht1]
  exact finiteChartSchurMatrix_ae_eq_integral _ u i

theorem complexFibreFrozenHeatParametrix_coordinates_ae (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (f : ComplexFibreLineL2 C σ hSmooth L P A H) (i : P.frames) :
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreFrozenHeatParametrix C σ hSmooth L P A H t f) i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenChartKernel C σ hSmooth L P A i j t x y *
          complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f j y := by
  rw [← complexFibreFrozenChartKernelOperator_coordinates C σ hSmooth L P A H t f]
  exact complexFibreFrozenChartKernelOperator_ae_eq_integral C σ hSmooth L P A H t ht ht1 _ i

theorem complexFibreFrozenResidualOperator_coordinates_ae (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (f : ComplexFibreLineL2 C σ hSmooth L P A H) (i : P.frames) :
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreFrozenResidualOperator C σ hSmooth L P A H t ht f) i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j t x y *
          complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f j y := by
  rw [← complexFibreFrozenResidualChartOperator_coordinates C σ hSmooth L P A H t ht f]
  exact complexFibreFrozenResidualChartOperator_ae_eq_integral C σ hSmooth L P A H t ht ht1 _ i

end ArithCoh.Archimedean
