module

public import RequestProject.Archimedean.HeatKernelMassComposition
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import RequestProject.Archimedean.HeatKernelFiniteTargetSquareIntegrability
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! The literal spatial composition is a Schur kernel and represents the
composition of the actual L2 operators. Finite target support and sup bounds
give joint L2 control and continuity of the spatial integral. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean
namespace L2SchurKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

def spatialComposition (S T : L2SchurKernel μ μ) : L2SchurKernel μ μ where
  kernel := spatialKernelCompose μ S.kernel T.kernel
  measurable := by
    have hm : Measurable (fun p : (X × X) × X =>
        S.kernel p.1.1 p.2 * T.kernel p.2 p.1.2) :=
      (S.measurable.comp (show Measurable (fun p : (X × X) × X =>
        (p.1.1,p.2)) from by fun_prop)).mul
      (T.measurable.comp (show Measurable (fun p : (X × X) × X =>
        (p.2,p.1.2)) from by fun_prop))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  rowConstant := S.rowConstant * T.rowConstant
  columnConstant := S.columnConstant * T.columnConstant
  rowConstant_nonneg := mul_nonneg S.rowConstant_nonneg T.rowConstant_nonneg
  columnConstant_nonneg := mul_nonneg S.columnConstant_nonneg T.columnConstant_nonneg
  row_integrable := fun x => (integrable_spatialKernelCompose_row μ S.measurable
    T.measurable x (S.kernel_row_integrable x) T.kernel_row_integrable T.row_bound).norm
  column_integrable := fun y => (integrable_spatialKernelCompose_column μ S.measurable
    T.measurable y S.kernel_column_integrable (T.kernel_column_integrable y)
    S.column_bound).norm
  row_bound := fun x => (spatialKernelCompose_row_mass_le μ S.measurable T.measurable
    x (S.kernel_row_integrable x) T.kernel_row_integrable T.row_bound).trans
    (mul_le_mul_of_nonneg_right (S.row_bound x) T.rowConstant_nonneg)
  column_bound := fun y => (spatialKernelCompose_column_mass_le μ S.measurable T.measurable
    y S.kernel_column_integrable (T.kernel_column_integrable y) S.column_bound).trans
    (mul_le_mul_of_nonneg_left (T.column_bound y) S.columnConstant_nonneg)

@[simp] theorem spatialComposition_kernel (S T : L2SchurKernel μ μ) (x y : X) :
    (S.spatialComposition T).kernel x y = ∫ z, S.kernel x z * T.kernel z y ∂μ := rfl

theorem spatialComposition_operator_apply_of_ae_bound
    (S T : L2SchurKernel μ μ) (u : Lp ℂ 2 μ) {M : ℝ}
    (hu : ∀ᵐ y ∂μ, ‖u y‖ ≤ M) :
    (S.spatialComposition T).operator u = S.operator (T.operator u) := by
  apply Lp.ext
  exact ((S.spatialComposition T).coeFn_toL2 u).trans
    (S.comp_ae_eq_spatial_integral T u (Eventually.of_forall fun x =>
      S.integrable_comp_product_of_ae_bound T u hu x)).symm

theorem spatialComposition_operator (S T : L2SchurKernel μ μ) :
    (S.spatialComposition T).operator = S.operator.comp T.operator := by
  have he : ((S.spatialComposition T).operator : Lp ℂ 2 μ → Lp ℂ 2 μ) =
      (S.operator.comp T.operator : Lp ℂ 2 μ → Lp ℂ 2 μ) := by
    have hd : DenseRange ((↑) : Lp.simpleFunc ℂ 2 μ → Lp ℂ 2 μ) :=
      Lp.simpleFunc.denseRange (by norm_num)
    apply hd.equalizer (S.spatialComposition T).operator.continuous
      (S.operator.comp T.operator).continuous
    funext f
    obtain ⟨M,hM⟩ := (Lp.simpleFunc.toSimpleFunc f).exists_forall_norm_le
    have hf : ∀ᵐ y ∂μ, ‖(f : Lp ℂ 2 μ) y‖ ≤ max M 0 := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f] with y hy
      rw [← hy]
      exact (hM y).trans (le_max_left M 0)
    exact S.spatialComposition_operator_apply_of_ae_bound T (f : Lp ℂ 2 μ) hf
  apply ContinuousLinearMap.ext
  intro u
  exact congrFun he u

theorem spatialComposition_sup_bound (S T : L2SchurKernel μ μ)
    {M : ℝ} (hM : 0 ≤ M) (hS : ∀ x y, ‖S.kernel x y‖ ≤ M) (x y : X) :
    ‖(S.spatialComposition T).kernel x y‖ ≤ M * T.columnConstant := by
  rw [spatialComposition_kernel]
  calc
    _ ≤ ∫ z, M * ‖T.kernel z y‖ ∂μ :=
      norm_integral_le_of_norm_le ((T.column_integrable y).const_mul M)
        (Eventually.of_forall fun z => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hS x z) (norm_nonneg _))
    _ = M * (∫ z, ‖T.kernel z y‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.column_bound y) hM

theorem spatialComposition_target_zero (S T : L2SchurKernel μ μ)
    {D : Set X} (hS : ∀ x ∉ D, ∀ y, S.kernel x y = 0)
    (x : X) (hx : x ∉ D) (y : X) : (S.spatialComposition T).kernel x y = 0 := by
  simp only [spatialComposition_kernel,hS x hx,zero_mul,integral_zero]

theorem spatialComposition_memLp_two (S T : L2SchurKernel μ μ)
    {D : Set X} (hD : MeasurableSet D) (hfinite : μ D ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) (hsup : ∀ x y, ‖S.kernel x y‖ ≤ M)
    (hsupport : ∀ x ∉ D, ∀ y, S.kernel x y = 0) :
    MemLp (Function.uncurry (S.spatialComposition T).kernel) 2 (μ.prod μ) ∧
      (∫ p : X × X, ‖(S.spatialComposition T).kernel p.1 p.2‖^2 ∂μ.prod μ) ≤
        ((M * T.columnConstant) * (S.rowConstant * T.rowConstant)) * μ.real D := by
  exact kernel_memLp_two_of_finite_target_support μ μ
    (S.spatialComposition T).kernel (S.spatialComposition T).measurable hD hfinite
    (mul_nonneg hM T.columnConstant_nonneg)
    (S.spatialComposition T).rowConstant_nonneg
    (S.spatialComposition T).row_integrable (S.spatialComposition T).row_bound
    (S.spatialComposition_sup_bound T hM hsup)
    (S.spatialComposition_target_zero T hsupport)

theorem spatialComposition_continuous [TopologicalSpace X] [FirstCountableTopology X]
    (S T : L2SchurKernel μ μ)
    (hSc : Continuous (Function.uncurry S.kernel))
    (hTc : Continuous (Function.uncurry T.kernel))
    {D : Set X} (hfinite : μ D ≠ ⊤)
    {M N : ℝ} (hM : 0 ≤ M)
    (hS : ∀ x y, ‖S.kernel x y‖ ≤ M) (hT : ∀ x y, ‖T.kernel x y‖ ≤ N)
    (hsupport : ∀ x ∉ D, ∀ y, T.kernel x y = 0) :
    Continuous (Function.uncurry (S.spatialComposition T).kernel) := by
  let F : (X × X) → X → ℂ := fun p z => S.kernel p.1 z * T.kernel z p.2
  have hm (p : X × X) : AEStronglyMeasurable (F p) (μ.restrict D) := by
    apply Measurable.aestronglyMeasurable
    exact (S.measurable.comp (show Measurable (fun z : X => (p.1,z)) from by fun_prop)).mul
      (T.measurable.comp (show Measurable (fun z : X => (z,p.2)) from by fun_prop))
  have hb (p : X × X) (z : X) : ‖F p z‖ ≤ M * N := by
    exact (norm_mul _ _).le.trans
      (mul_le_mul (hS p.1 z) (hT z p.2) (norm_nonneg _) hM)
  have hc (z : X) : Continuous (fun p => F p z) :=
    (hSc.comp (show Continuous (fun p : X × X => (p.1,z)) from by fun_prop)).mul
      (hTc.comp (show Continuous (fun p : X × X => (z,p.2)) from by fun_prop))
  have hi : Continuous (fun p => ∫ z in D, F p z ∂μ) :=
    continuous_of_dominated hm (fun p => Eventually.of_forall (hb p))
      (integrableOn_const hfinite : IntegrableOn (fun _ : X => M * N) D μ)
      (Eventually.of_forall hc)
  apply hi.congr
  intro p
  change (∫ z in D, F p z ∂μ) = ∫ z, F p z ∂μ
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  change S.kernel p.1 z * T.kernel z p.2 = 0
  rw [hsupport z hz p.2,mul_zero]

end L2SchurKernel
end ArithCoh.Archimedean
