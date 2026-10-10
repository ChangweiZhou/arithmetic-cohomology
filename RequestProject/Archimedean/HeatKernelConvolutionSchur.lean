module

public import RequestProject.Archimedean.HeatKernelSchurConvolutionAbsolute

/-! The literal time-space convolution is itself a Schur kernel, with its
row and column constants equal to the integral of the actual mass profiles. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

namespace L2SchurKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem operator_norm_le_of_mass (S : L2SchurKernel μ μ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ x, (∫ y, ‖S.kernel x y‖ ∂μ) ≤ B)
    (hcol : ∀ y, (∫ x, ‖S.kernel x y‖ ∂μ) ≤ B) : ‖S.operator‖ ≤ B := by
  let R : L2SchurKernel μ μ :=
    { kernel := S.kernel
      measurable := S.measurable
      rowConstant := B
      columnConstant := B
      rowConstant_nonneg := hB
      columnConstant_nonneg := hB
      row_integrable := S.row_integrable
      column_integrable := S.column_integrable
      row_bound := hrow
      column_bound := hcol }
  have he : S.operator = R.operator := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    exact (S.coeFn_toL2 u).trans (R.coeFn_toL2 u).symm
  rw [he]
  exact R.operator_norm_le.trans_eq (Real.sqrt_mul_self hB)

end L2SchurKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K L : ℝ → X → X → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (hL : MeasureHeatKernelEnvelope μ L q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))

include hK hL htT in
theorem heatConvolutionProfile_nonneg :
    0 ≤ ∫ s in Ioo 0 t, p (t - s) * q s := by
  apply integral_nonneg_of_ae
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
    mul_nonneg
      (hK.nonneg (t - s) (sub_pos.mpr hs.2) ((sub_le_self t hs.1.le).trans htT))
      (hL.nonneg s hs.1 (hs.2.le.trans htT)))

def measureHeatConvolutionSchurKernel : L2SchurKernel μ μ where
  kernel := measureHeatConvolution μ K L t
  measurable := (measurable_measureHeatConvolution μ hK hL).comp
    (show Measurable (fun v : X × X => (t, v.1, v.2)) from by fun_prop)
  rowConstant := ∫ s in Ioo 0 t, p (t - s) * q s
  columnConstant := ∫ s in Ioo 0 t, p (t - s) * q s
  rowConstant_nonneg := heatConvolutionProfile_nonneg μ hK hL htT
  columnConstant_nonneg := heatConvolutionProfile_nonneg μ hK hL htT
  row_integrable := fun x => (integrable_measureHeatConvolution_row μ hK hL htT hpq x).norm
  column_integrable := fun y => (integrable_measureHeatConvolution_column μ hK hL htT hpq y).norm
  row_bound := measureHeatConvolution_row_mass_le μ hK hL htT hpq
  column_bound := measureHeatConvolution_column_mass_le μ hK hL htT hpq

@[simp] theorem measureHeatConvolutionSchurKernel_kernel :
    (measureHeatConvolutionSchurKernel μ hK hL htT hpq).kernel =
      measureHeatConvolution μ K L t := rfl

@[simp] theorem measureHeatConvolutionSchurKernel_rowConstant :
    (measureHeatConvolutionSchurKernel μ hK hL htT hpq).rowConstant =
      ∫ s in Ioo 0 t, p (t - s) * q s := rfl

@[simp] theorem measureHeatConvolutionSchurKernel_columnConstant :
    (measureHeatConvolutionSchurKernel μ hK hL htT hpq).columnConstant =
      ∫ s in Ioo 0 t, p (t - s) * q s := rfl

end ArithCoh.Archimedean
