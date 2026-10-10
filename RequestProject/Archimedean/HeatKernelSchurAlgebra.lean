module

public import RequestProject.Archimedean.HeatKernelSchurConvolutionAbsolute

/-! Literal finite sums and differences of Schur kernels act by the same
finite sums and differences of their genuine L2 operators. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

namespace L2SchurKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def zeroKernel : L2SchurKernel μ μ where
  kernel := fun _ _ => 0
  measurable := measurable_const
  rowConstant := 0
  columnConstant := 0
  rowConstant_nonneg := le_rfl
  columnConstant_nonneg := le_rfl
  row_integrable := fun _ => by simp
  column_integrable := fun _ => by simp
  row_bound := fun _ => by simp
  column_bound := fun _ => by simp

theorem kernel_column_integrable (S : L2SchurKernel μ μ) (y : X) :
    Integrable (fun x => S.kernel x y) μ :=
  (S.column_integrable y).mono'
    (S.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall (fun _ => le_rfl))

def difference (S R : L2SchurKernel μ μ) : L2SchurKernel μ μ where
  kernel := fun x y => S.kernel x y - R.kernel x y
  measurable := S.measurable.sub R.measurable
  rowConstant := S.rowConstant + R.rowConstant
  columnConstant := S.columnConstant + R.columnConstant
  rowConstant_nonneg := add_nonneg S.rowConstant_nonneg R.rowConstant_nonneg
  columnConstant_nonneg := add_nonneg S.columnConstant_nonneg R.columnConstant_nonneg
  row_integrable := fun x => ((S.kernel_row_integrable x).sub (R.kernel_row_integrable x)).norm
  column_integrable := fun y => ((S.kernel_column_integrable y).sub (R.kernel_column_integrable y)).norm
  row_bound := by
    intro x
    calc
      _ ≤ ∫ y, ‖S.kernel x y‖ + ‖R.kernel x y‖ ∂μ :=
        integral_mono ((S.kernel_row_integrable x).sub (R.kernel_row_integrable x)).norm
          ((S.row_integrable x).add (R.row_integrable x)) (fun y => norm_sub_le _ _)
      _ = (∫ y, ‖S.kernel x y‖ ∂μ) + ∫ y, ‖R.kernel x y‖ ∂μ :=
        integral_add (S.row_integrable x) (R.row_integrable x)
      _ ≤ _ := add_le_add (S.row_bound x) (R.row_bound x)
  column_bound := by
    intro y
    calc
      _ ≤ ∫ x, ‖S.kernel x y‖ + ‖R.kernel x y‖ ∂μ :=
        integral_mono ((S.kernel_column_integrable y).sub (R.kernel_column_integrable y)).norm
          ((S.column_integrable y).add (R.column_integrable y)) (fun x => norm_sub_le _ _)
      _ = (∫ x, ‖S.kernel x y‖ ∂μ) + ∫ x, ‖R.kernel x y‖ ∂μ :=
        integral_add (S.column_integrable y) (R.column_integrable y)
      _ ≤ _ := add_le_add (S.column_bound y) (R.column_bound y)

@[simp] theorem difference_kernel (S R : L2SchurKernel μ μ) (x y : X) :
    (S.difference R).kernel x y = S.kernel x y - R.kernel x y := rfl

theorem difference_operator (S R : L2SchurKernel μ μ) :
    (S.difference R).operator = S.operator - R.operator := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(S.difference R).coeFn_toL2 u, S.coeFn_toL2 u, R.coeFn_toL2 u,
    Lp.coeFn_sub (S.operator u) (R.operator u), S.kernel_apply_integrable u,
    R.kernel_apply_integrable u] with x hd hs hr hsub his hir
  change (S.difference R).operator u x =
    ∫ y, (S.difference R).kernel x y * u y ∂μ at hd
  change S.operator u x = ∫ y, S.kernel x y * u y ∂μ at hs
  change R.operator u x = ∫ y, R.kernel x y * u y ∂μ at hr
  change (S.difference R).operator u x = (S.operator u - R.operator u) x
  rw [hd, hsub]
  simp only [Pi.sub_apply, hs, hr, difference_kernel, sub_mul]
  exact integral_sub his hir

private theorem lp_coeFn_finset_sum {I : Type*} (s : Finset I) (f : I → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx hs
    simpa only [Pi.add_apply, hs] using hx

theorem operator_eq_sum_of_kernel_sum {I : Type*} [Fintype I]
    (S : L2SchurKernel μ μ) (R : I → L2SchurKernel μ μ)
    (hk : ∀ x y, S.kernel x y = ∑ i : I, (R i).kernel x y) (u : Lp ℂ 2 μ) :
    S.operator u = ∑ i : I, (R i).operator u := by
  classical
  have hr : ∀ᵐ x ∂μ, ∀ i : I,
      (R i).operator u x = ∫ y, (R i).kernel x y * u y ∂μ :=
    ae_all_iff.mpr (fun i => (R i).coeFn_toL2 u)
  have hi : ∀ᵐ x ∂μ, ∀ i : I, Integrable (fun y => (R i).kernel x y * u y) μ :=
    ae_all_iff.mpr (fun i => (R i).kernel_apply_integrable u)
  apply Lp.ext
  filter_upwards [S.coeFn_toL2 u, lp_coeFn_finset_sum (Finset.univ : Finset I)
    (fun i => (R i).operator u), hr, hi] with x hx hsum hR hI
  change S.operator u x = ∫ y, S.kernel x y * u y ∂μ at hx
  rw [hx, hsum]
  simp_rw [hk, Finset.sum_mul, hR]
  exact integral_finset_sum _ (fun i _ => hI i)

end L2SchurKernel

end ArithCoh.Archimedean
