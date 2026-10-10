module

public import RequestProject.Archimedean.HeatKernelSchurOperator
public import RequestProject.Archimedean.HeatKernelFiniteTargetSquareIntegrability
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The basis-square sum of the existing literal Schur integral operator.
The identity is derived from Parseval for conjugated kernel rows and
integration of the nonnegative square sums. The finite-target application
derives joint L2 integrability from the actual row mass and sup bounds. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

theorem complexL2_norm_sq_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem complexHilbertBasis_hasSum_inner_norm_sq
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ι ℂ E) (v : E) :
    HasSum (fun i => ‖inner ℂ v (b i)‖^2) (‖v‖^2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner v v)
  have hp (i : ι) :
      (inner ℂ v (b i) * inner ℂ (b i) v).re = ‖inner ℂ v (b i)‖^2 := by
    rw [← inner_conj_symm (𝕜 := ℂ) (b i) v]
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hv : (inner ℂ v v).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  simpa only [hp,hv] using h

theorem complexL2_hasSum_sq_kernel_row
    {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (k : Y → ℂ) (hk : MemLp k 2 ν) :
    HasSum (fun i => ‖∫ y, k y * b i y ∂ν‖^2) (∫ y, ‖k y‖^2 ∂ν) := by
  have hc : MemLp (fun y => star (k y)) 2 ν := by
    simpa only [Pi.star_apply] using hk.star
  let g : Lp ℂ 2 ν := hc.toLp (fun y => star (k y))
  have hi (i : ι) : inner ℂ g (b i) = ∫ y, k y * b i y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    change b i y * star (g y) = k y * b i y
    rw [hy, star_star, mul_comm]
  have hn : ‖g‖^2 = ∫ y, ‖k y‖^2 ∂ν := by
    rw [complexL2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    change ‖g y‖^2 = ‖k y‖^2
    rw [hy, norm_star]
  simpa only [hi, hn] using complexHilbertBasis_hasSum_inner_norm_sq b g

namespace L2SchurKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem hasSum_operator_norm_sq (S : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hK : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    HasSum (fun i => ‖S.operator (b i)‖^2)
      (∫ z : X × Y, ‖S.kernel z.1 z.2‖^2 ∂μ.prod ν) := by
  have hsq : Integrable (fun z : X × Y => ‖S.kernel z.1 z.2‖^2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm S.measurable.aestronglyMeasurable).1 hK
  have hr : ∀ᵐ x ∂μ, MemLp (S.kernel x) 2 ν := by
    filter_upwards [hsq.prod_right_ae] with x hx
    have hm : Measurable (S.kernel x) :=
      S.measurable.comp (show Measurable (fun y : Y => (x,y)) from by fun_prop)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hx
  have ha : ∀ᵐ x ∂μ, ∀ i : ι,
      S.operator (b i) x = ∫ y, S.kernel x y * b i y ∂ν := by
    apply eventually_countable_forall.2
    intro i
    exact S.coeFn_toL2 (b i)
  have hp : ∀ᵐ x ∂μ, HasSum (fun i => ‖S.operator (b i) x‖^2)
      (∫ y, ‖S.kernel x y‖^2 ∂ν) := by
    filter_upwards [hr,ha] with x hx hax
    simpa only [hax] using complexL2_hasSum_sq_kernel_row b (S.kernel x) hx
  have ht : Integrable (fun x => ∑' i, ‖S.operator (b i) x‖^2) μ := by
    apply hsq.integral_prod_left.congr
    filter_upwards [hp] with x hx
    exact hx.tsum_eq.symm
  have h := hasSum_integral_of_dominated_convergence
    (fun i x => ‖S.operator (b i) x‖^2)
    (fun i => ((Lp.stronglyMeasurable (S.operator (b i))).measurable.norm.pow_const 2).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_sq,le_refl])
    (hp.mono fun x hx => hx.summable) ht hp
  rw [← integral_prod _ hsq] at h
  simpa only [← complexL2_norm_sq_integral] using h

theorem hasSum_operator_norm_sq_of_finite_target_support (S : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    {D : Set X} (hD : MeasurableSet D) (hDfinite : μ D ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) (hsup : ∀ x y, ‖S.kernel x y‖ ≤ M)
    (hsupport : ∀ x ∉ D, ∀ y, S.kernel x y = 0) :
    HasSum (fun i => ‖S.operator (b i)‖^2)
        (∫ z : X × Y, ‖S.kernel z.1 z.2‖^2 ∂μ.prod ν) ∧
      (∑' i, ‖S.operator (b i)‖^2) ≤ (M*S.rowConstant)*μ.real D := by
  obtain ⟨hi,hb⟩ := kernel_memLp_two_of_finite_target_support μ ν S.kernel
    S.measurable hD hDfinite hM S.rowConstant_nonneg
    S.row_integrable S.row_bound hsup hsupport
  have hs := S.hasSum_operator_norm_sq b hi
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq]
  exact hb

end L2SchurKernel

end ArithCoh.Archimedean
