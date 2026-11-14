module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernelSemigroup
public import RequestProject.Jorgenson.Degeneration.SpinRadialKernelBounds

/-! # Actual Volterra/composed kernel equals the canonical native heat kernel

Uniqueness is proved row by row from L2 and a countable Hilbert basis. The
infinite source/target cylinder is never declared jointly square-integrable.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialSchur_row_memLp_two_of_sup
    (S : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ))
    {M : ℝ} (hS : ∀ x y, ‖S.kernel x y‖ ≤ M) (x : ℝ) :
    MemLp (S.kernel x) 2 (volume : Measure ℝ) := by
  have hm : Measurable (S.kernel x) := S.measurable.comp measurable_prodMk_left
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply ((S.row_integrable x).const_mul M).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right (hS x y) (norm_nonneg (S.kernel x y))]

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)

theorem spinRadialGlobalKernel_eq_canonical_ae {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ RadialL2) :
    Function.uncurry (spinRadialGlobalKernel ℓ hℓ n t) =ᵐ[(volume : Measure ℝ).prod volume]
      Function.uncurry (spinRadialCanonicalKernel ℓ hℓ n ht) := by
  let S := spinRadialGlobalHeatSchur ℓ hℓ n t ht
  have hsup : ∀ x y, ‖S.kernel x y‖ ≤ spinRadialGlobalKernelBound ℓ hℓ n t ht := by
    simpa only [spinRadialGlobalKernel,dif_pos ht] using spinRadialGlobalKernel_sup ℓ hℓ n ht
  have hrow (x : ℝ) : MemLp (S.kernel x) 2 (volume : Measure ℝ) :=
    radialSchur_row_memLp_two_of_sup S hsup x
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : ι,
      (∫ y, S.kernel x y * b i y) = radialModeHeatBounded ℓ hℓ n ht (b i) x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [S.coeFn_toL2 (b i),radialModeHeatBounded_ae ℓ hℓ n ht (b i)] with x hx hy
    change S.operator (b i) x = _ at hx
    rw [spinRadialGlobalHeatSchur_operator ℓ hℓ n ht] at hx
    exact hx.symm.trans hy.symm
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      S.kernel x =ᵐ[volume] spinRadialCanonicalKernel ℓ hℓ n ht x := by
    filter_upwards [hall] with x hx
    let q : RadialL2 := (hrow x).star.toLp (fun y => star (S.kernel x y))
    have hi (i : ι) : inner ℂ q (b i) = radialModeHeatBounded ℓ hℓ n ht (b i) x := by
      rw [L2.inner_def,← hx i]
      apply integral_congr_ae
      filter_upwards [(hrow x).star.coeFn_toLp] with y hy
      change b i y * star (q y) = _
      change q y = star (S.kernel x y) at hy
      rw [hy,star_star,mul_comm]
    have hq : q = radialModeHeatPointRiesz ℓ hℓ n ht x := by
      apply b.repr.injective
      apply lp.ext
      funext i
      rw [b.repr_apply_apply,b.repr_apply_apply]
      apply star_injective
      change (starRingEnd ℂ) (inner ℂ (b i) q) =
        (starRingEnd ℂ) (inner ℂ (b i) (radialModeHeatPointRiesz ℓ hℓ n ht x))
      rw [inner_conj_symm,inner_conj_symm,hi,radialModeHeatPointRiesz_inner]
    filter_upwards [(hrow x).star.coeFn_toLp,
      spinRadialCanonicalKernel_row_ae ℓ hℓ n ht x] with y hy hz
    have hqy : radialModeHeatPointRiesz ℓ hℓ n ht x y = star (S.kernel x y) := by
      rw [← hq]
      exact hy
    rw [hz,hqy,star_star]
  have hm : MeasurableSet {p : ℝ × ℝ | S.kernel p.1 p.2 =
      spinRadialCanonicalKernel ℓ hℓ n ht p.1 p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.preimage
      (S.measurable.prodMk (spinRadialCanonicalKernel_measurable ℓ hℓ n ht))
  have hp := (Measure.ae_prod_iff_ae_ae hm).mpr hae
  change ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
    spinRadialGlobalKernel ℓ hℓ n t z.1 z.2 = spinRadialCanonicalKernel ℓ hℓ n ht z.1 z.2
  simpa only [spinRadialGlobalKernel,dif_pos ht] using hp

end ArithCoh.Jorgenson.Degeneration.Spin
