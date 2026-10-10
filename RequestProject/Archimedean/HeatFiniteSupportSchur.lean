module

public import RequestProject.Archimedean.HeatKernelSchurOperator
public import RequestProject.Archimedean.HeatKernelFiniteTargetSquareIntegrability

/-! A measurable bounded kernel with two finite supports defines its
actual Schur operator and has a jointly L2 kernel. The mass constants are
constructed from the two support measures. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory

namespace ArithCoh.Archimedean

theorem finiteSupport_norm_integrable_mass
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : Measurable f) (S : Set X) (hS : MeasurableSet S)
    (hfinite : μ S ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, ‖f x‖ ≤ M) (hzero : ∀ x, x ∉ S → f x = 0) :
    Integrable (fun x => ‖f x‖) μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ M*μ.real S := by
  have hi : Integrable (S.indicator (fun _ : X => M)) μ :=
    (integrableOn_const hfinite).integrable_indicator hS
  have hb (x : X) : ‖f x‖ ≤ S.indicator (fun _ => M) x := by
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx] using hbound x
    · simp only [hzero x hx,norm_zero,indicator_of_notMem hx,le_refl]
  have hfi : Integrable (fun x => ‖f x‖) μ := hi.mono' hf.norm.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [norm_norm] using hb x)
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ∫ x, S.indicator (fun _ => M) x ∂μ := integral_mono hfi hi hb
    _ = M*μ.real S := by rw [integral_indicator_const _ hS,smul_eq_mul,mul_comm]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
  (K : X → Y → ℂ) (hK : Measurable (Function.uncurry K))
  (S : Set X) (T : Set Y) (hS : MeasurableSet S) (hT : MeasurableSet T)
  (hSfinite : μ S ≠ ⊤) (hTfinite : ν T ≠ ⊤)
  (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x y, ‖K x y‖ ≤ M)
  (htarget : ∀ x y, x ∉ S → K x y = 0)
  (hsource : ∀ x y, y ∉ T → K x y = 0)

def finiteSupportSchurKernel : L2SchurKernel μ ν where
  kernel := K
  measurable := hK
  rowConstant := M*ν.real T
  columnConstant := M*μ.real S
  rowConstant_nonneg := mul_nonneg hM ENNReal.toReal_nonneg
  columnConstant_nonneg := mul_nonneg hM ENNReal.toReal_nonneg
  row_integrable x := (finiteSupport_norm_integrable_mass ν (K x)
    (hK.comp (measurable_const.prodMk measurable_id)) T hT hTfinite hM
    (hbound x) (hsource x)).1
  column_integrable y := (finiteSupport_norm_integrable_mass μ (fun x => K x y)
    (hK.comp (measurable_id.prodMk measurable_const)) S hS hSfinite hM
    (fun x => hbound x y) (fun x hx => htarget x y hx)).1
  row_bound x := (finiteSupport_norm_integrable_mass ν (K x)
    (hK.comp (measurable_const.prodMk measurable_id)) T hT hTfinite hM
    (hbound x) (hsource x)).2
  column_bound y := (finiteSupport_norm_integrable_mass μ (fun x => K x y)
    (hK.comp (measurable_id.prodMk measurable_const)) S hS hSfinite hM
    (fun x => hbound x y) (fun x hx => htarget x y hx)).2

include hK hS hT hSfinite hTfinite hM hbound htarget hsource in
theorem finiteSupportSchurKernel_memLp :
    MemLp (Function.uncurry K) 2 (μ.prod ν) :=
  (kernel_memLp_two_of_finite_target_support μ ν K hK hS hSfinite hM
    (mul_nonneg hM (show 0 ≤ ν.real T from ENNReal.toReal_nonneg))
    (finiteSupportSchurKernel μ ν K hK S T hS hT hSfinite hTfinite M hM hbound htarget hsource).row_integrable
    (finiteSupportSchurKernel μ ν K hK S T hS hT hSfinite hTfinite M hM hbound htarget hsource).row_bound
    hbound (fun x hx y => htarget x y hx)).1

end ArithCoh.Archimedean
