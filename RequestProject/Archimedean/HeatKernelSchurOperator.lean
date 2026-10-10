module

public import RequestProject.Archimedean.HeatKernelSchurBound

/-! Constructing the actual L2 operator of a measurable integral kernel
with uniformly bounded row and column masses. The norm and linearity are
derived from its literal integrals, using the proved Schur inequality. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure L2SchurKernel (μ : Measure X) (ν : Measure Y) where
  kernel : X → Y → ℂ
  measurable : Measurable (Function.uncurry kernel)
  rowConstant : ℝ
  columnConstant : ℝ
  rowConstant_nonneg : 0 ≤ rowConstant
  columnConstant_nonneg : 0 ≤ columnConstant
  row_integrable : ∀ x, Integrable (fun y => ‖kernel x y‖) ν
  column_integrable : ∀ y, Integrable (fun x => ‖kernel x y‖) μ
  row_bound : ∀ x, (∫ y, ‖kernel x y‖ ∂ν) ≤ rowConstant
  column_bound : ∀ y, (∫ x, ‖kernel x y‖ ∂μ) ≤ columnConstant

namespace L2SchurKernel

variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  (S : L2SchurKernel μ ν)

theorem kernel_apply_memLp (f : Lp ℂ 2 ν) :
    MemLp (fun x => ∫ y, S.kernel x y * f y ∂ν) 2 μ :=
  (heatKernel_schur_memLp_and_energy μ ν S.kernel f S.measurable
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f) S.rowConstant_nonneg S.columnConstant_nonneg
    S.row_integrable S.column_integrable S.row_bound S.column_bound).2.1

theorem kernel_apply_integrable (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => S.kernel x y * f y) ν :=
  (heatKernel_schur_memLp_and_energy μ ν S.kernel f S.measurable
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f) S.rowConstant_nonneg S.columnConstant_nonneg
    S.row_integrable S.column_integrable S.row_bound S.column_bound).1

def toL2 (f : Lp ℂ 2 ν) : Lp ℂ 2 μ :=
  (S.kernel_apply_memLp f).toLp (fun x => ∫ y, S.kernel x y * f y ∂ν)

theorem coeFn_toL2 (f : Lp ℂ 2 ν) :
    (S.toL2 f : X → ℂ) =ᵐ[μ] (fun x => ∫ y, S.kernel x y * f y ∂ν) :=
  (S.kernel_apply_memLp f).coeFn_toLp

private theorem complexL2_norm_sq {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} (f : Lp ℂ 2 ρ) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem toL2_norm_sq_le (f : Lp ℂ 2 ν) :
    ‖S.toL2 f‖ ^ 2 ≤ S.rowConstant * S.columnConstant * ‖f‖ ^ 2 := by
  rw [complexL2_norm_sq, complexL2_norm_sq]
  have h := (heatKernel_schur_memLp_and_energy μ ν S.kernel f S.measurable
    (Lp.stronglyMeasurable f).measurable (Lp.memLp f) S.rowConstant_nonneg S.columnConstant_nonneg
    S.row_integrable S.column_integrable S.row_bound S.column_bound).2.2
  convert h using 1
  apply integral_congr_ae
  filter_upwards [S.coeFn_toL2 f] with x hx
  rw [hx]

theorem toL2_norm_le (f : Lp ℂ 2 ν) :
    ‖S.toL2 f‖ ≤ Real.sqrt (S.rowConstant * S.columnConstant) * ‖f‖ := by
  have h := S.toL2_norm_sq_le f
  have hs := Real.sq_sqrt (mul_nonneg S.rowConstant_nonneg S.columnConstant_nonneg)
  have hp : 0 ≤ Real.sqrt (S.rowConstant * S.columnConstant) * ‖f‖ := by positivity
  nlinarith [norm_nonneg (S.toL2 f)]

theorem toL2_add (f g : Lp ℂ 2 ν) : S.toL2 (f + g) = S.toL2 f + S.toL2 g := by
  apply Lp.ext
  filter_upwards [S.coeFn_toL2 (f + g), S.coeFn_toL2 f, S.coeFn_toL2 g,
    Lp.coeFn_add (S.toL2 f) (S.toL2 g), S.kernel_apply_integrable f,
    S.kernel_apply_integrable g] with x hsum hf hg hadd hfi hgi
  rw [hsum, hadd]
  simp only [Pi.add_apply]
  rw [hf, hg]
  calc
    _ = ∫ y, S.kernel x y * (f y + g y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with y hy
      simp only [hy, Pi.add_apply]
    _ = _ := by simp_rw [mul_add]; exact integral_add hfi hgi

theorem toL2_smul (c : ℂ) (f : Lp ℂ 2 ν) : S.toL2 (c • f) = c • S.toL2 f := by
  apply Lp.ext
  filter_upwards [S.coeFn_toL2 (c • f), S.coeFn_toL2 f,
    Lp.coeFn_smul c (S.toL2 f)] with x hcf hf hsmul
  rw [hcf, hsmul]
  simp only [Pi.smul_apply]
  rw [hf]
  calc
    _ = ∫ y, c * (S.kernel x y * f y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f] with y hy
      rw [hy]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [integral_const_mul]; rfl

/-- The genuine bounded integral operator on all complex L2 inputs. -/
def operator : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  ({ toFun := S.toL2
     map_add' := S.toL2_add
     map_smul' := S.toL2_smul } : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ).mkContinuous
    (Real.sqrt (S.rowConstant * S.columnConstant)) S.toL2_norm_le

theorem operator_apply (f : Lp ℂ 2 ν) : S.operator f = S.toL2 f := rfl

theorem operator_norm_le : ‖S.operator‖ ≤ Real.sqrt (S.rowConstant * S.columnConstant) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) S.toL2_norm_le

end L2SchurKernel

end ArithCoh.Archimedean
