module

public import RequestProject.Archimedean.HeatKernelMassSupProfile
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! A genuine joint L2 kernel from the existing mass/sup bounds and finite
target support. This supplies kernel-square integrability before any basis
sum or trace argument. No Hilbert-Schmidt or trace identity is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem kernel_memLp_two_of_finite_target_support
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (K : X → Y → ℂ) (hm : Measurable (Function.uncurry K))
    {S : Set X} (hS : MeasurableSet S) (hSfinite : μ S ≠ ⊤)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hrow : ∀ x, Integrable (fun y => ‖K x y‖) ν)
    (hmass : ∀ x, (∫ y, ‖K x y‖ ∂ν) ≤ C)
    (hsup : ∀ x y, ‖K x y‖ ≤ M)
    (hsupport : ∀ x ∉ S, ∀ y, K x y = 0) :
    MemLp (Function.uncurry K) 2 (μ.prod ν) ∧
      (∫ z : X × Y, ‖K z.1 z.2‖^2 ∂μ.prod ν) ≤ (M*C)*μ.real S := by
  have hmsq : Measurable (fun z : X × Y => ‖K z.1 z.2‖^2) := hm.norm.pow_const 2
  have hsq (x : X) (y : Y) : ‖K x y‖^2 ≤ M*‖K x y‖ := by
    calc
      ‖K x y‖^2 = ‖K x y‖*‖K x y‖ := sq _
      _ ≤ M*‖K x y‖ := mul_le_mul_of_nonneg_right (hsup x y) (norm_nonneg _)
  have hirow (x : X) : Integrable (fun y => ‖K x y‖^2) ν := by
    have hmrow : Measurable (fun y => ‖K x y‖^2) :=
      hmsq.comp (show Measurable (fun y : Y => (x,y)) from by fun_prop)
    apply ((hrow x).const_mul M).mono' hmrow.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs,abs_sq] using hsq x y
  have hrowbound (x : X) :
      (∫ y, ‖K x y‖^2 ∂ν) ≤ S.indicator (fun _ => M*C) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      calc
        _ ≤ ∫ y, M*‖K x y‖ ∂ν :=
          integral_mono (hirow x) ((hrow x).const_mul M) (hsq x)
        _ = M*(∫ y, ‖K x y‖ ∂ν) := integral_const_mul _ _
        _ ≤ M*C := mul_le_mul_of_nonneg_left (hmass x) hM
    · simp only [hsupport x hx, norm_zero, zero_pow (by decide : 2 ≠ 0),
        integral_zero, Set.indicator_of_notMem hx,le_refl]
  have hib : Integrable (S.indicator (fun _ : X => M*C)) μ :=
    (integrableOn_const hSfinite).integrable_indicator hS
  have hiF : Integrable (fun x => ∫ y, ‖K x y‖^2 ∂ν) μ := by
    apply hib.mono' hmsq.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg fun y => sq_nonneg ‖K x y‖)]
      exact hrowbound x
  have hip : Integrable (fun z : X × Y => ‖K z.1 z.2‖^2) (μ.prod ν) := by
    apply (integrable_prod_iff hmsq.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hirow,?_⟩
    simpa only [Real.norm_eq_abs,abs_sq] using hiF
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hip,?_⟩
  rw [integral_prod _ hip]
  calc
    _ ≤ ∫ x, S.indicator (fun _ : X => M*C) x ∂μ := integral_mono hiF hib hrowbound
    _ = μ.real S*(M*C) := by rw [integral_indicator_const _ hS]; rfl
    _ = _ := mul_comm _ _

theorem measureHeatKernel_memLp_two_of_finite_target_support
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K : ℝ → X → X → ℂ} {p : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope μ K p T) (ht : 0 < t) (htT : t ≤ T)
    {S : Set X} (hS : MeasurableSet S) (hSfinite : μ S ≠ ⊤)
    (hsupport : ∀ x ∉ S, ∀ y, K t x y = 0) :
    MemLp (Function.uncurry (K t)) 2 (μ.prod μ) ∧
      (∫ z : X × X, ‖K t z.1 z.2‖^2 ∂μ.prod μ) ≤ (p t)^2/t*μ.real S := by
  have hp := hK.nonneg t ht htT
  obtain ⟨hi,hb⟩ := kernel_memLp_two_of_finite_target_support μ μ (K t)
    (MeasureHeatKernelEnvelope.joint_at μ hK t) hS hSfinite
    (div_nonneg hp ht.le) hp
    (fun x => (hK.row_integrable t ht htT x).norm)
    (hK.row_mass t ht htT) (hK.sup_bound t ht htT) hsupport
  refine ⟨hi,?_⟩
  convert hb using 1 <;> ring

end ArithCoh.Archimedean
