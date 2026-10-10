module

public import RequestProject.Archimedean.HeatKernelSchurRowParseval
public import RequestProject.Archimedean.HilbertBasisProductDiagonalSummability

/-! Mixed kernel Parseval and the spatial diagonal integral for the
adjoint product of two genuine L2 Schur operators. All mixed integrability
is derived from the two actual kernel-square integrability statements. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

private theorem complex_norm_inner_le_half_squares (z w : ℂ) :
    ‖inner ℂ z w‖ ≤ (‖z‖^2 + ‖w‖^2)/2 := by
  apply (norm_inner_le_norm z w).trans
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

namespace L2SchurKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem integrable_kernel_inner (S T : L2SchurKernel μ ν)
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν))
    (hT : MemLp (Function.uncurry T.kernel) 2 (μ.prod ν)) :
    Integrable (fun z : X × Y => inner ℂ (S.kernel z.1 z.2) (T.kernel z.1 z.2)) (μ.prod ν) := by
  have hs := (memLp_two_iff_integrable_sq_norm S.measurable.aestronglyMeasurable).1 hS
  have ht := (memLp_two_iff_integrable_sq_norm T.measurable.aestronglyMeasurable).1 hT
  apply ((hs.add ht).div_const 2).mono'
    (S.measurable.aestronglyMeasurable.inner T.measurable.aestronglyMeasurable)
  exact Eventually.of_forall fun z => complex_norm_inner_le_half_squares _ _

theorem hasSum_operator_inner (S T : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν))
    (hT : MemLp (Function.uncurry T.kernel) 2 (μ.prod ν)) :
    HasSum (fun i => inner ℂ (S.operator (b i)) (T.operator (b i)))
      (∫ z : X × Y, inner ℂ (S.kernel z.1 z.2) (T.kernel z.1 z.2) ∂μ.prod ν) := by
  have hs := (memLp_two_iff_integrable_sq_norm S.measurable.aestronglyMeasurable).1 hS
  have ht := (memLp_two_iff_integrable_sq_norm T.measurable.aestronglyMeasurable).1 hT
  have hmajor : ∀ᵐ x ∂μ, HasSum
      (fun i => (‖S.operator (b i) x‖^2 + ‖T.operator (b i) x‖^2)/2)
      (((∫ y, ‖S.kernel x y‖^2 ∂ν) + (∫ y, ‖T.kernel x y‖^2 ∂ν))/2) := by
    filter_upwards [S.ae_hasSum_operator_values_norm_sq b hS,
      T.ae_hasSum_operator_values_norm_sq b hT] with x hsx htx
    exact (hsx.add htx).div_const 2
  have hmajorInt : Integrable
      (fun x => ∑' i, (‖S.operator (b i) x‖^2 + ‖T.operator (b i) x‖^2)/2) μ := by
    apply ((hs.integral_prod_left.add ht.integral_prod_left).div_const 2).congr
    filter_upwards [hmajor] with x hx
    exact hx.tsum_eq.symm
  have h := hasSum_integral_of_dominated_convergence
    (fun i x => (‖S.operator (b i) x‖^2 + ‖T.operator (b i) x‖^2)/2)
    (fun i => (Lp.stronglyMeasurable (S.operator (b i))).aestronglyMeasurable.inner
      (Lp.stronglyMeasurable (T.operator (b i))).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun x => complex_norm_inner_le_half_squares _ _)
    (hmajor.mono fun x hx => hx.summable) hmajorInt
    (S.ae_hasSum_operator_values_inner T b hS hT)
  rw [← integral_prod _ (S.integrable_kernel_inner T hS hT)] at h
  simpa only [← L2.inner_def] using h

/-- The literal spatial product of the conjugated first kernel with the
second kernel; its diagonal is integrable by the preceding mixed bound. -/
def spatialAdjointProductKernel (S T : L2SchurKernel μ ν) (y z : Y) : ℂ :=
  ∫ x, inner ℂ (S.kernel x y) (T.kernel x z) ∂μ

theorem adjoint_product_diagonal_spatial_integral (S T : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν))
    (hT : MemLp (Function.uncurry T.kernel) 2 (μ.prod ν)) :
    Integrable (fun y => S.spatialAdjointProductKernel T y y) ν ∧
      Summable (fun i => ‖inner ℂ (b i) ((S.operator.adjoint.comp T.operator) (b i))‖) ∧
      HasSum (fun i => inner ℂ (b i) ((S.operator.adjoint.comp T.operator) (b i)))
        (∫ y, S.spatialAdjointProductKernel T y y ∂ν) := by
  have hicross := S.integrable_kernel_inner T hS hT
  have hdiag := complexHilbertBasis_adjoint_product_diagonal_summable b S.operator T.operator
    (S.hasSum_operator_norm_sq b hS).summable (T.hasSum_operator_norm_sq b hT).summable
  refine ⟨hicross.integral_prod_right,hdiag.1,?_⟩
  have h := S.hasSum_operator_inner T b hS hT
  rw [integral_prod_symm _ hicross] at h
  have heq (i : ι) : inner ℂ (b i) ((S.operator.adjoint.comp T.operator) (b i)) =
      inner ℂ (S.operator (b i)) (T.operator (b i)) :=
    S.operator.adjoint_inner_right (b i) (T.operator (b i))
  simpa only [heq,spatialAdjointProductKernel] using h

theorem hasSum_adjoint_self_diagonal_kernel_norm (S : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    HasSum (fun i => inner ℂ (b i) ((S.operator.adjoint.comp S.operator) (b i)))
      (((∫ z : X × Y, ‖S.kernel z.1 z.2‖^2 ∂μ.prod ν) : ℝ) : ℂ) := by
  have hs := S.hasSum_operator_norm_sq b hS
  have h := complexHilbertBasis_adjoint_self_diagonal_hasSum b S.operator hs.summable
  rwa [hs.tsum_eq] at h

theorem integral_spatialAdjointProductKernel_self (S : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    (∫ y, S.spatialAdjointProductKernel S y y ∂ν) =
      (((∫ z : X × Y, ‖S.kernel z.1 z.2‖^2 ∂μ.prod ν) : ℝ) : ℂ) :=
  (S.adjoint_product_diagonal_spatial_integral S b hS hS).2.2.unique
    (S.hasSum_adjoint_self_diagonal_kernel_norm b hS)

end L2SchurKernel

end ArithCoh.Archimedean
