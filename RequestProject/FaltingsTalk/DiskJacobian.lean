import Mathlib

/-! # Faltings talk §3, M4b: holomorphic change of variables and disk automorphisms

* `lintegral_image_holomorphic`: for `f` injective and complex differentiable on a measurable
  `s ⊆ ℂ`, `∫⁻_{f(s)} g = ∫⁻_s |f'|² · (g ∘ f)` (the real Jacobian of `z ↦ a z` is `|a|²`).
* `diskMobius a v = (v + a)/(1 + ā v)`: for `|a| < 1` it maps the unit disk injectively into
  itself, with derivative `(1 − |a|²)/(1 + ā v)²`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace ArithCoh.FaltingsTalk

/-- The real determinant of multiplication by `a` on `ℂ` is `|a|²`. -/
theorem det_complexSmulRight (a : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ).det =
      Complex.normSq a := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  have : LinearMap.det ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a : ℂ →ₗ[ℂ] ℂ)) = a := by
    have h : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a : ℂ →ₗ[ℂ] ℂ)) =
        LinearMap.mulRight ℂ a := by
      ext; simp
    rw [h, LinearMap.det_mulRight]
  rw [this]
  rfl

/-- **Holomorphic change of variables** for nonnegative integrands. -/
theorem lintegral_image_holomorphic {s : Set ℂ} (hs : MeasurableSet s) {f f' : ℂ → ℂ}
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z) (hinj : InjOn f s) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in f '' s, g z = ∫⁻ z in s, ENNReal.ofReal (Complex.normSq (f' z)) * g (f z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (f' := fun z => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f' z)).restrictScalars ℝ)
    (fun z hz => ((hf z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj g]
  simp_rw [det_complexSmulRight, abs_of_nonneg (Complex.normSq_nonneg _)]

/-! ### Disk automorphisms -/

/-- The disk automorphism `v ↦ (v + a)/(1 + ā v)`, sending `0` to `a`. -/
def diskMobius (a v : ℂ) : ℂ := (v + a) / (1 + conj a * v)

/-- Its derivative `(1 − |a|²)/(1 + ā v)²`. -/
def diskMobiusDeriv (a v : ℂ) : ℂ := (1 - a * conj a) / (1 + conj a * v) ^ 2

theorem diskMobius_normSq_identity (a v : ℂ) :
    Complex.normSq (1 + conj a * v) - Complex.normSq (v + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq v) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem diskMobius_den_ne_zero {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    1 + conj a * v ≠ 0 := by
  intro h
  have h1 : conj a * v = -1 := by linear_combination h
  have h2 : ‖conj a * v‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg v]
  rw [h1, norm_neg, norm_one] at h2
  exact lt_irrefl _ h2

theorem diskMobius_mem {a v : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    diskMobius a v ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at ha hv ⊢
  have hd := diskMobius_den_ne_zero ha hv
  have hid := diskMobius_normSq_identity a v
  have hna : Complex.normSq a < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hnv : Complex.normSq v < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
  have hlt : Complex.normSq (v + a) < Complex.normSq (1 + conj a * v) := by
    nlinarith [mul_pos (sub_pos.mpr hna) (sub_pos.mpr hnv)]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt
  rw [diskMobius, norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  nlinarith [norm_nonneg (v + a), norm_nonneg (1 + conj a * v)]

theorem diskMobius_hasDerivAt {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    HasDerivAt (diskMobius a) (diskMobiusDeriv a v) v := by
  have hd := diskMobius_den_ne_zero ha hv
  have h := ((hasDerivAt_id v).add_const a).div
    (((hasDerivAt_id v).const_mul (conj a)).const_add 1) hd
  unfold diskMobius diskMobiusDeriv
  convert h using 1
  simp only [id, mul_one]
  ring

theorem diskMobius_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (diskMobius a) (ball (0 : ℂ) 1) := by
  intro v hv w hw h
  rw [mem_ball_zero_iff] at hv hw
  have hdv := diskMobius_den_ne_zero ha hv
  have hdw := diskMobius_den_ne_zero ha hw
  unfold diskMobius at h
  rw [div_eq_div_iff hdv hdw] at h
  have hna : a * conj a ≠ 1 := by
    rw [Complex.mul_conj]
    intro h1
    have : Complex.normSq a = 1 := by exact_mod_cast h1
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg a]
  have : (v - w) * (1 - a * conj a) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd (sub_eq_zero.mp h1).symm hna

theorem diskMobius_zero (a : ℂ) : diskMobius a 0 = a := by simp [diskMobius]

theorem norm_diskMobiusDeriv_zero (a : ℂ) : ‖diskMobiusDeriv a 0‖ = |1 - ‖a‖ ^ 2| := by
  simp only [diskMobiusDeriv, mul_zero, add_zero, one_pow, div_one]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end ArithCoh.FaltingsTalk
