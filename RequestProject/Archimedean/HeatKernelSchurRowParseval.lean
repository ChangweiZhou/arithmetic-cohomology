module

public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum

/-! Rowwise mixed Parseval for the existing genuine Schur operators.
The conjugated rows and almost-everywhere L2 facts are constructed from
the actual jointly square-integrable kernels. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

def complexL2_conjugatedRow {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (k : Y → ℂ) (hk : MemLp k 2 ν) : Lp ℂ 2 ν :=
  hk.star.toLp (star k)

theorem complexL2_conjugatedRow_inner
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (k : Y → ℂ) (hk : MemLp k 2 ν) (f : Lp ℂ 2 ν) :
    inner ℂ (complexL2_conjugatedRow k hk) f = ∫ y, k y * f y ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.star.coeFn_toLp] with y hy
  change f y * star (hk.star.toLp (star k) y) = k y * f y
  rw [hy]
  simp only [Pi.star_apply,star_star,mul_comm]

theorem complexL2_hasSum_kernel_row_inner
    {Y ι : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (s t : Y → ℂ)
    (hs : MemLp s 2 ν) (ht : MemLp t 2 ν) :
    HasSum (fun i => inner ℂ (∫ y, s y * b i y ∂ν) (∫ y, t y * b i y ∂ν))
      (∫ y, inner ℂ (s y) (t y) ∂ν) := by
  let gs := complexL2_conjugatedRow s hs
  let gt := complexL2_conjugatedRow t ht
  have hcoeff (i : ι) : inner ℂ gt (b i) * inner ℂ (b i) gs =
      inner ℂ (∫ y, s y * b i y ∂ν) (∫ y, t y * b i y ∂ν) := by
    rw [← inner_conj_symm (𝕜 := ℂ) (b i) gs,
      complexL2_conjugatedRow_inner, complexL2_conjugatedRow_inner]
    rfl
  have hpair : inner ℂ gt gs = ∫ y, inner ℂ (s y) (t y) ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hs.star.coeFn_toLp,ht.star.coeFn_toLp] with y hsy hty
    change hs.star.toLp (star s) y * star (ht.star.toLp (star t) y) =
      t y * star (s y)
    rw [hsy,hty]
    simp only [Pi.star_apply,star_star,mul_comm]
  simpa only [hcoeff,hpair] using b.hasSum_inner_mul_inner gt gs

namespace L2SchurKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem ae_kernel_row_memLp_two (S : L2SchurKernel μ ν)
    (hK : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (S.kernel x) 2 ν := by
  have hsq := (memLp_two_iff_integrable_sq_norm S.measurable.aestronglyMeasurable).1 hK
  filter_upwards [hsq.prod_right_ae] with x hx
  have hm : Measurable (S.kernel x) :=
    S.measurable.comp (show Measurable (fun y : Y => (x,y)) from by fun_prop)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hx

theorem ae_hasSum_operator_values_norm_sq (S : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hK : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, HasSum (fun i => ‖S.operator (b i) x‖^2)
      (∫ y, ‖S.kernel x y‖^2 ∂ν) := by
  have ha : ∀ᵐ x ∂μ, ∀ i : ι, S.operator (b i) x = ∫ y, S.kernel x y * b i y ∂ν :=
    eventually_countable_forall.2 (fun i => S.coeFn_toL2 (b i))
  filter_upwards [S.ae_kernel_row_memLp_two hK,ha] with x hx hax
  simpa only [hax] using complexL2_hasSum_sq_kernel_row b (S.kernel x) hx

theorem ae_hasSum_operator_values_inner (S T : L2SchurKernel μ ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν))
    (hT : MemLp (Function.uncurry T.kernel) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, HasSum (fun i => inner ℂ (S.operator (b i) x) (T.operator (b i) x))
      (∫ y, inner ℂ (S.kernel x y) (T.kernel x y) ∂ν) := by
  have haS : ∀ᵐ x ∂μ, ∀ i : ι, S.operator (b i) x = ∫ y, S.kernel x y * b i y ∂ν :=
    eventually_countable_forall.2 (fun i => S.coeFn_toL2 (b i))
  have haT : ∀ᵐ x ∂μ, ∀ i : ι, T.operator (b i) x = ∫ y, T.kernel x y * b i y ∂ν :=
    eventually_countable_forall.2 (fun i => T.coeFn_toL2 (b i))
  filter_upwards [S.ae_kernel_row_memLp_two hS,T.ae_kernel_row_memLp_two hT,haS,haT]
    with x hs ht has hat
  simpa only [has,hat] using complexL2_hasSum_kernel_row_inner b (S.kernel x) (T.kernel x) hs ht

end L2SchurKernel

end ArithCoh.Archimedean
