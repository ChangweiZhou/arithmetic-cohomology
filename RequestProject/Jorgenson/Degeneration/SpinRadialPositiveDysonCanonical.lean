module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonIdentification
public import RequestProject.Jorgenson.Degeneration.SpinRadialCountableBasis

/-! The positive Gaussian series agrees almost everywhere with the SAME
canonical native spin kernel, by actual countable Hilbert-basis uniqueness. -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialSchur_eq_original_canonical_ae
    (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)
    (S : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ))
    (hS : S.operator = radialModeHeat ℓ hℓ n t)
    {M : ℝ} (hsup : ∀ x y, ‖S.kernel x y‖ ≤ M) :
    Function.uncurry S.kernel =ᵐ[(volume : Measure ℝ).prod volume]
      Function.uncurry (spinRadialCanonicalKernel ℓ hℓ n ht) := by
  let b := radialHilbertBasis
  have hrow (x : ℝ) : MemLp (S.kernel x) 2 (volume : Measure ℝ) :=
    radialSchur_row_memLp_two_of_sup S hsup x
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ i : radialHilbertBasisIndex,
      (∫ y, S.kernel x y * b i y) = radialModeHeatBounded ℓ hℓ n ht (b i) x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [S.coeFn_toL2 (b i),radialModeHeatBounded_ae ℓ hℓ n ht (b i)] with x hx hy
    change S.operator (b i) x = _ at hx
    rw [hS] at hx
    exact hx.symm.trans hy.symm
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      S.kernel x =ᵐ[volume] spinRadialCanonicalKernel ℓ hℓ n ht x := by
    filter_upwards [hall] with x hx
    let q : RadialL2 := (hrow x).star.toLp (fun y => star (S.kernel x y))
    have hi (i : radialHilbertBasisIndex) : inner ℂ q (b i) = radialModeHeatBounded ℓ hℓ n ht (b i) x := by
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
  exact hp

theorem radialPositiveDysonKernel_eq_canonical_ae (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (fun p : ℝ × ℝ => (radialPositiveDysonKernel ℓ (Cylinder.frequency n (1 / 2)) t p.1 p.2 : ℂ))
      =ᵐ[(volume : Measure ℝ).prod volume] Function.uncurry (spinRadialCanonicalKernel ℓ hℓ n ht) := by
  apply radialSchur_eq_original_canonical_ae ℓ hℓ n ht
    (radialPositiveDysonSchur ℓ (Cylinder.frequency n (1 / 2)) hℓ t ht)
    (radialPositiveDysonOperator_eq_modeHeat ℓ hℓ n ht ht1)
  intro x y
  change ‖(radialPositiveDysonKernel ℓ (Cylinder.frequency n (1 / 2)) t x y : ℂ)‖ ≤
    Real.exp (t / 2) * (Real.sqrt t)⁻¹
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ _ hℓ ht x y)]
  exact (radialPositiveDysonKernel_uniform_gaussian ℓ _ hℓ ht x y).trans
    (mul_le_mul_of_nonneg_left (radialGaussianKernel_le_inv_sqrt ht x y) (Real.exp_pos _).le)

end ArithCoh.Jorgenson.Degeneration.Spin
