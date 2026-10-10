module

public import RequestProject.Archimedean.FiniteChartPlaneL2Assembly
public import RequestProject.Archimedean.FiniteChartSchurSlice

/-! The entrywise finite Schur matrix is the literal counted-plane
integral operator transported through the actual L² array equivalence. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (S : L2SchurKernel (finiteChartPlaneMeasure I) (finiteChartPlaneMeasure I))

theorem finiteChartPlaneL2ToArray_schur
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) :
    finiteChartPlaneL2ToArray I (S.operator u) =
      finiteChartSchurOperator I S (finiteChartPlaneL2ToArray I u) := by
  funext i
  apply Lp.ext
  have hs := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (S.coeFn_toL2 u)) i
  have hi := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (S.kernel_apply_integrable u)) i
  filter_upwards [finiteChartPlaneL2Slice_ae I (S.operator u) i, hs, hi,
    finiteChartSchurOperator_ae_eq_integral I S (finiteChartPlaneL2ToArray I u) i]
    with x hx hsx hix hmx
  change finiteChartPlaneL2Slice I (S.operator u) i x = _
  rw [hx, S.operator_apply, hsx, integral_finiteChartPlaneMeasure I _ hix, hmx]
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [finiteChartPlaneL2Slice_ae I u j] with y hy
  change S.kernel (i,x) (j,y) * u (j,y) =
    S.kernel (i,x) (j,y) * finiteChartPlaneL2Slice I u j y
  rw [hy]

theorem finiteChartSchurOperator_counted_factorization
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    finiteChartSchurOperator I S u =
      finiteChartPlaneL2ToArray I
        (S.operator (finiteChartPlaneL2FromArray I u)) := by
  rw [finiteChartPlaneL2ToArray_schur]
  congr 1
  funext i
  exact (finiteChartPlaneL2Slice_assemble I u i).symm

theorem finiteChartSchurOperator_eq_counted_comp :
    finiteChartSchurOperator I S =
      (finiteChartPlaneL2ToArray I).comp
        (S.operator.comp (finiteChartPlaneL2FromArray I)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact finiteChartSchurOperator_counted_factorization I S u

end ArithCoh.Archimedean
