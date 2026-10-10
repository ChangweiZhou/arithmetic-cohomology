module

public import RequestProject.Archimedean.HeatKernelSchurOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The conjugate-transpose Schur kernel and its genuine Hilbert adjoint.
Absolute Fubini for arbitrary L2 inputs follows from the actual row and
column mass bounds, without requiring joint kernel-square integrability. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean
namespace L2SchurKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Conjugate transpose, with the existing row and column constants swapped. -/
def adjointKernel (S : L2SchurKernel μ ν) : L2SchurKernel ν μ where
  kernel y x := star (S.kernel x y)
  measurable := continuous_star.measurable.comp (S.measurable.comp measurable_swap)
  rowConstant := S.columnConstant
  columnConstant := S.rowConstant
  rowConstant_nonneg := S.columnConstant_nonneg
  columnConstant_nonneg := S.rowConstant_nonneg
  row_integrable y := by simpa only [norm_star] using S.column_integrable y
  column_integrable x := by simpa only [norm_star] using S.row_integrable x
  row_bound y := by simpa only [norm_star] using S.column_bound y
  column_bound x := by simpa only [norm_star] using S.row_bound x

@[simp] theorem adjointKernel_kernel (S : L2SchurKernel μ ν) (y : Y) (x : X) :
    S.adjointKernel.kernel y x = star (S.kernel x y) := rfl

theorem integrable_kernel_input_norm_sq (S : L2SchurKernel μ ν) (f : Lp ℂ 2 ν) :
    Integrable (fun p : X × Y => ‖S.kernel p.1 p.2‖ * ‖f p.2‖^2) (μ.prod ν) := by
  let W : X × Y → ℝ := fun p => ‖S.kernel p.1 p.2‖ * ‖f p.2‖^2
  have hf := (Lp.stronglyMeasurable f).measurable
  have hWm : Measurable W :=
    S.measurable.norm.mul ((hf.comp measurable_snd).norm.pow_const 2)
  have hf2 : Integrable (fun y => ‖f y‖^2) ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 (Lp.memLp f)
  have hcol (y : Y) : Integrable (fun x => W (x,y)) μ :=
    (S.column_integrable y).mul_const (‖f y‖^2)
  have hnorm (y : Y) : (∫ x, ‖W (x,y)‖ ∂μ) =
      (∫ x, ‖S.kernel x y‖ ∂μ) * ‖f y‖^2 := by
    simp only [W,norm_mul,norm_norm,norm_pow]
    exact integral_mul_const _ _
  have hi : Integrable (fun y => ∫ x, ‖W (x,y)‖ ∂μ) ν := by
    apply (hf2.const_mul S.columnConstant).mono'
      (hWm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _)),hnorm]
      exact mul_le_mul_of_nonneg_right (S.column_bound y) (sq_nonneg _)
  exact (integrable_prod_iff' hWm.aestronglyMeasurable).2
    ⟨Eventually.of_forall hcol,hi⟩

theorem integrable_kernel_output_norm_sq (S : L2SchurKernel μ ν) (g : Lp ℂ 2 μ) :
    Integrable (fun p : X × Y => ‖S.kernel p.1 p.2‖ * ‖g p.1‖^2) (μ.prod ν) := by
  have h := (S.adjointKernel.integrable_kernel_input_norm_sq g).swap
  change Integrable
    (fun p : X × Y => ‖star (S.kernel p.1 p.2)‖ * ‖g p.1‖^2) (μ.prod ν) at h
  simpa only [norm_star] using h

/-- The literal tested product is absolutely integrable for every pair
of L2 vectors; its majorant is the half-sum of the two weighted squares. -/
theorem integrable_test_product (S : L2SchurKernel μ ν)
    (f : Lp ℂ 2 ν) (g : Lp ℂ 2 μ) :
    Integrable (fun p : X × Y => S.kernel p.1 p.2 * f p.2 * star (g p.1))
      (μ.prod ν) := by
  have hm : Measurable
      (fun p : X × Y => S.kernel p.1 p.2 * f p.2 * star (g p.1)) :=
    (S.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).mul
      (continuous_star.measurable.comp
        ((Lp.stronglyMeasurable g).measurable.comp measurable_fst))
  apply (((S.integrable_kernel_input_norm_sq f).add
    (S.integrable_kernel_output_norm_sq g)).div_const 2).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    simp only [norm_mul,norm_star,Pi.add_apply]
    have h := mul_nonneg (norm_nonneg (S.kernel p.1 p.2))
      (sq_nonneg (‖f p.2‖ - ‖g p.1‖))
    nlinarith

/-- The constructed integral operator is exactly the Hilbert adjoint. -/
theorem adjointKernel_operator (S : L2SchurKernel μ ν) :
    S.adjointKernel.operator = S.operator.adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro g f
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ y, ∫ x, S.kernel x y * f y * star (g x) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [S.adjointKernel.coeFn_toL2 g] with y hy
      change f y * star (S.adjointKernel.toL2 g y) = _
      rw [hy]
      change f y * star (∫ x, star (S.kernel x y) * g x ∂μ) = _
      have hc : star (∫ x, star (S.kernel x y) * g x ∂μ) =
          ∫ x, star (star (S.kernel x y) * g x) ∂μ :=
        (integral_conj (f := fun x => star (S.kernel x y) * g x) (μ := μ)).symm
      rw [hc,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change f y * star (star (S.kernel x y) * g x) = _
        simp only [star_mul,star_star]
        ring
    _ = ∫ x, ∫ y, S.kernel x y * f y * star (g x) ∂ν ∂μ :=
      (integral_integral_swap (S.integrable_test_product f g)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [S.coeFn_toL2 f] with x hx
      change (∫ y, S.kernel x y * f y * star (g x) ∂ν) =
        S.toL2 f x * star (g x)
      rw [hx,integral_mul_const]

theorem adjointKernel_memLp_two (S : L2SchurKernel μ ν)
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    MemLp (Function.uncurry S.adjointKernel.kernel) 2 (ν.prod μ) := by
  exact hS.star.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))

end L2SchurKernel
end ArithCoh.Archimedean
