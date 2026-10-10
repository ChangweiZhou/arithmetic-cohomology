module

public import RequestProject.Archimedean.FiniteChartPlaneMeasure
public import RequestProject.Archimedean.FiniteChartSchurMatrix

/-! Restricting a genuine Schur kernel on counted chart planes to entries.
The resulting finite matrix acts on the ordinary product norm, retaining the
finite cardinality factor. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  (S : L2SchurKernel (finiteChartPlaneMeasure I) (finiteChartPlaneMeasure I))

def finiteChartSchurKernelEntry (i j : I) : L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) where
  kernel := fun x y => S.kernel (i, x) (j, y)
  measurable := S.measurable.comp
    (show Measurable (fun p : ℂ × ℂ => ((i, p.1), (j, p.2))) from by fun_prop)
  rowConstant := S.rowConstant
  columnConstant := S.columnConstant
  rowConstant_nonneg := S.rowConstant_nonneg
  columnConstant_nonneg := S.columnConstant_nonneg
  row_integrable := fun x => Measure.ae_count_iff.mp (S.row_integrable (i, x)).prod_right_ae j
  column_integrable := fun y => Measure.ae_count_iff.mp (S.column_integrable (j, y)).prod_right_ae i
  row_bound := by
    intro x
    refine le_trans ?_ (S.row_bound (i, x))
    rw [integral_finiteChartPlaneMeasure I _ (S.row_integrable (i, x))]
    exact Finset.single_le_sum (f := fun k : I => ∫ y : ℂ, ‖S.kernel (i, x) (k, y)‖)
      (fun k _ => integral_nonneg (fun y : ℂ => norm_nonneg (S.kernel (i, x) (k, y))))
      (Finset.mem_univ j)
  column_bound := by
    intro y
    refine le_trans ?_ (S.column_bound (j, y))
    rw [integral_finiteChartPlaneMeasure I _ (S.column_integrable (j, y))]
    exact Finset.single_le_sum (f := fun k : I => ∫ x : ℂ, ‖S.kernel (k, x) (j, y)‖)
      (fun k _ => integral_nonneg (fun x : ℂ => norm_nonneg (S.kernel (k, x) (j, y))))
      (Finset.mem_univ i)

@[simp] theorem finiteChartSchurKernelEntry_kernel (i j : I) (x y : ℂ) :
    (finiteChartSchurKernelEntry I S i j).kernel x y = S.kernel (i, x) (j, y) := rfl

def finiteChartSchurOperator :
    (I → Lp ℂ 2 (volume : Measure ℂ)) →L[ℂ] (I → Lp ℂ 2 (volume : Measure ℂ)) :=
  finiteChartSchurMatrix (finiteChartSchurKernelEntry I S)

theorem finiteChartSchurOperator_norm_le {B : ℝ} (hB : 0 ≤ B)
    (hrow : S.rowConstant ≤ B) (hcol : S.columnConstant ≤ B) :
    ‖finiteChartSchurOperator I S‖ ≤ (Fintype.card I : ℝ) * B :=
  finiteChartSchurMatrix_norm_le _ hB (fun _ _ => hrow) (fun _ _ => hcol)

theorem finiteChartSchurOperator_ae_eq_integral
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) (i : I) :
    (finiteChartSchurOperator I S u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : I, ∫ y : ℂ, S.kernel (i, x) (j, y) * u j y :=
  finiteChartSchurMatrix_ae_eq_integral (finiteChartSchurKernelEntry I S) u i

end ArithCoh.Archimedean
