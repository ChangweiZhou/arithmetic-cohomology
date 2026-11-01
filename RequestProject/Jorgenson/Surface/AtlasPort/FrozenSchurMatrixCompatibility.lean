module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayEntrySchur
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualSupport
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenReceivingColumns
public import RequestProject.Archimedean.ChartCompactSchurReceiving
public import RequestProject.Archimedean.FiniteChartSchurMatrix

/-! Integration copy of the accepted genuine entry-operator and finite-matrix identification.
The individual-cutoff source helper has a distinct name from the common-support
helper, so this module composes with the actual residual-series continuity closure. The receiving
map is the larger-cutoff lift, and its column transport identity has already
been proved from the original frame and partition data. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

private theorem continuous_positive_kernel_slice (K : ℝ → ℂ → ℂ → ℂ)
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℂ => K p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) : Continuous (fun p : ℂ × ℂ => K t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (hc.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show (t, p.1, p.2) ∈ Ioi 0 ×ˢ (univ : Set (ℂ × ℂ)) from ⟨ht, mem_univ _⟩))).comp
      (f := fun q : ℂ × ℂ => (t, q.1, q.2)) (x := p)
      (continuous_const.prodMk continuous_id).continuousAt

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreFrozenReceivingCoordinate (i j : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.proj i : (P.frames → ChartL2) →L[ℂ] ChartL2).comp
    ((complexFibreLineL2FiniteCoordinates 𝔛 P A H).comp
      (complexFibreFrozenResidualReceivingMap 𝔛 P A H j))

theorem complexFibreFrozenChartKernel_source_zero (i j : P.frames) (t : ℝ) (x : ℂ) {y : ℂ}
    (hy : y ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    complexFibreFrozenChartKernel 𝔛 P A i j t x y = 0 := by
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenLocalPlaneKernel,
    chartSourceFrozenHeatKernel_source_zero _ _ _ t _ hy, Complex.ofReal_zero,
    ite_self, mul_zero]

theorem complexFibreFrozenResidualChartKernel_source_zero_of_notMem_cutoff (i j : P.frames) (t : ℝ) (x : ℂ) {y : ℂ}
    (hy : y ∉ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y = 0 := by
  have hc : y ∉ tsupport (postcompComplex (complexFibrePartitionTargetCutoff 𝔛 P j)) :=
    fun h => hy (postcompComplex_support _ h)
  simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenResidualLocalPlaneKernel,
    chartCompactResidualKernel_source_zero _ _ _ _ _ _ _ _ t _ hc, mul_zero, ite_self]

theorem complexFibreFrozenChartEntrySchurKernel_operator (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (u : ChartL2) :
    (complexFibreFrozenChartEntrySchurKernel 𝔛 P A H i j t ht ht1).operator u =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreFrozenResidualReceivingMap 𝔛 P A H j
          (complexFibreLocalFrozenHeatOperator 𝔛 P A j t u)) i := by
  let hE := (exists_complexFibreFrozenChartEntry_envelope 𝔛 P A H i j).choose_spec.2
  apply compactSchur_operator_eq_receiving_columns
    (complexFibreFrozenChartEntrySchurKernel 𝔛 P A H i j t ht ht1)
    (complexFibreFrozenReceivingCoordinate 𝔛 P A H i j)
    (complexFibreLocalFrozenHeatOperator 𝔛 P A j t)
    (fun y => chartTestL2 (complexFibreFrozenHeatTestColumn 𝔛 P A H j t y))
    (complexFibreCutoffOverlapCompact 𝔛 P i j)
    (tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j)
    (complexFibrePartitionTargetCutoff 𝔛 P j).hasCompactSupport
    (complexFibreFrozenHeatColumn_receiving_ae 𝔛 P A H i j ht)
    (fun x y hx => complexFibreFrozenChartKernel_target_zero 𝔛 P A i j t hx y)
    (fun x y hy => complexFibreFrozenChartKernel_source_zero 𝔛 P A i j t x hy)
    (continuous_positive_kernel_slice _
      (continuousOn_complexFibreFrozenChartKernel 𝔛 P A i j) ht)
    (B := complexFibreFrozenChartEntryConstant 𝔛 P A H i j / t)
    (div_nonneg (complexFibreFrozenChartEntryConstant_pos 𝔛 P A H i j).le ht.le)
    (hE.sup_bound t ht ht1) u
    (complexFibreFrozenHeatColumn_integrable 𝔛 P A H j ht u)
    (complexFibreLocalFrozenHeatOperator_eq_integral_columns 𝔛 P A H j ht u)

theorem complexFibreFrozenResidualChartEntrySchurKernel_operator (i j : P.frames)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (u : ChartL2) :
    (complexFibreFrozenResidualChartEntrySchurKernel 𝔛 P A H i j t ht ht1).operator u =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreFrozenResidualReceivingMap 𝔛 P A H j
          (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht u)) i := by
  let hE := (exists_complexFibreFrozenResidualChartEntry_envelope 𝔛 P A H i j).choose_spec.2
  apply compactSchur_operator_eq_receiving_columns
    (complexFibreFrozenResidualChartEntrySchurKernel 𝔛 P A H i j t ht ht1)
    (complexFibreFrozenReceivingCoordinate 𝔛 P A H i j)
    (complexFibreLocalFrozenResidualOperator 𝔛 P A H j t ht)
    (fun y => chartTestL2 (complexFibreFrozenResidualTestColumn 𝔛 P A H j t y))
    (complexFibreCutoffOverlapCompact 𝔛 P i j)
    (tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibreCutoffOverlapCompact_isCompact 𝔛 P i j)
    (complexFibrePartitionTargetCutoff 𝔛 P j).hasCompactSupport
    (complexFibreFrozenResidualColumn_receiving_ae 𝔛 P A H i j ht)
    (fun x y hx => complexFibreFrozenResidualChartKernel_target_zero 𝔛 P A H i j t hx y)
    (fun x y hy => complexFibreFrozenResidualChartKernel_source_zero_of_notMem_cutoff 𝔛 P A H i j t x hy)
    (continuous_positive_kernel_slice _
      (continuousOn_complexFibreFrozenResidualChartKernel 𝔛 P A H i j) ht)
    (B := (complexFibreFrozenResidualChartEntryConstant 𝔛 P A H i j / Real.sqrt t) / t)
    (by apply div_nonneg _ ht.le; apply div_nonneg
          (complexFibreFrozenResidualChartEntryConstant_pos 𝔛 P A H i j).le (Real.sqrt_nonneg _))
    (hE.sup_bound t ht ht1) u
    (complexFibreFrozenResidualColumn_integrable 𝔛 P A H j ht u)
    (complexFibreLocalFrozenResidualOperator_eq_integral_columns 𝔛 P A H j ht u)

theorem complexFibreFrozenResidualChartOperator_eq_schurMatrix (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    complexFibreFrozenResidualChartOperator 𝔛 P A H t ht =
      finiteChartSchurMatrix (fun i j =>
        complexFibreFrozenResidualChartEntrySchurKernel 𝔛 P A H i j t ht ht1) := by
  classical
  apply ContinuousLinearMap.ext
  intro u
  funext i
  rw [finiteChartSchurMatrix_apply]
  simp_rw [complexFibreFrozenResidualChartEntrySchurKernel_operator]
  change complexFibreLineL2FiniteCoordinates 𝔛 P A H
    (complexFibreFrozenResidualFromArray 𝔛 P A H t ht u) i = _
  rw [complexFibreFrozenResidualFromArray_apply, map_sum, Finset.sum_apply]

theorem complexFibreFrozenChartKernelOperator_eq_schurMatrix (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    complexFibreFrozenChartKernelOperator 𝔛 P A H t =
      finiteChartSchurMatrix (fun i j =>
        complexFibreFrozenChartEntrySchurKernel 𝔛 P A H i j t ht ht1) := by
  classical
  apply ContinuousLinearMap.ext
  intro u
  funext i
  rw [finiteChartSchurMatrix_apply]
  simp_rw [complexFibreFrozenChartEntrySchurKernel_operator]
  change complexFibreLineL2FiniteCoordinates 𝔛 P A H
    (complexFibreFiniteChartSynthesis 𝔛 P A H
      (complexFibreFrozenChartDiagonal 𝔛 P A t u)) i = _
  rw [complexFibreFiniteChartSynthesis_apply, map_sum, Finset.sum_apply]
  rfl

theorem complexFibreFrozenChartKernelOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (u : P.frames → ChartL2) (i : P.frames) :
    (complexFibreFrozenChartKernelOperator 𝔛 P A H t u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenChartKernel 𝔛 P A i j t x y * u j y := by
  rw [complexFibreFrozenChartKernelOperator_eq_schurMatrix 𝔛 P A H t ht ht1]
  exact finiteChartSchurMatrix_ae_eq_integral _ u i

theorem complexFibreFrozenResidualChartOperator_ae_eq_integral (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (u : P.frames → ChartL2) (i : P.frames) :
    (complexFibreFrozenResidualChartOperator 𝔛 P A H t ht u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y * u j y := by
  rw [complexFibreFrozenResidualChartOperator_eq_schurMatrix 𝔛 P A H t ht ht1]
  exact finiteChartSchurMatrix_ae_eq_integral _ u i

theorem complexFibreFrozenHeatParametrix_coordinates_ae (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (f : ComplexFibreLineL2 𝔛 P A H) (i : P.frames) :
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H
      (complexFibreFrozenHeatParametrix 𝔛 P A H t f) i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenChartKernel 𝔛 P A i j t x y *
          complexFibreLineL2FiniteCoordinates 𝔛 P A H f j y := by
  rw [← complexFibreFrozenChartKernelOperator_coordinates 𝔛 P A H t f]
  exact complexFibreFrozenChartKernelOperator_ae_eq_integral 𝔛 P A H t ht ht1 _ i

theorem complexFibreFrozenResidualOperator_coordinates_ae (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) (f : ComplexFibreLineL2 𝔛 P A H) (i : P.frames) :
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H
      (complexFibreFrozenResidualOperator 𝔛 P A H t ht f) i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : P.frames, ∫ y : ℂ,
        complexFibreFrozenResidualChartKernel 𝔛 P A H i j t x y *
          complexFibreLineL2FiniteCoordinates 𝔛 P A H f j y := by
  rw [← complexFibreFrozenResidualChartOperator_coordinates 𝔛 P A H t ht f]
  exact complexFibreFrozenResidualChartOperator_ae_eq_integral 𝔛 P A H t ht ht1 _ i

end ArithCoh.Archimedean.AtlasPort