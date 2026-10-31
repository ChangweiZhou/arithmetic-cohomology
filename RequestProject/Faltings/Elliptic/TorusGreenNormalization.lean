module

public import RequestProject.Faltings.Elliptic.TorusGreenAverage
public import RequestProject.Faltings.Elliptic.ModularEigenMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The normalization `∫ g_τ dμ = 0` (row E07, milestone M20b)

With `μ = dx dy / b` on `X = C/⟨1, τ⟩` (fundamental parallelogram `P`),
`∫_P g_τ dμ = 0` (`faltingsEllipticTorusGreen_integral_eq_zero`): the explicit
`g_τ = log‖θ‖(τ, · + (1+τ)/2) - log‖η‖(τ)` is the *normalized* Green function, i.e. the constant
`c` of p. 418 is `-log‖η‖(τ) = -(1/24) log‖Δ‖(τ)`. Also `g_τ` is integrable on `P`
(`faltingsEllipticTorusGreen_integrable_cube`).

Proof: change of variables to `(0,1]²` (`faltingsElliptic_integral_parallelogram`), Fubini,
and the horizontal averages `∫₀¹ g_τ(s + tτ) ds = -πb (t² - t + 1/6)`, whose `t`-integral is `0`.
Integrability: `g_τ` is bounded above on the compact `P̄`, and `|g| = 2 g⁺ - g`.

The printed route of p. 418 — the conditionally convergent Fourier series of `g(0, z)` — is not
used; it is recorded as the named statement `FaltingsEllipticPrintedGreenExpansion`.
-/

@[expose] public noncomputable section

open Complex Filter Topology MeasureTheory
open scoped Real

namespace ArithCoh.Faltings.Elliptic

theorem faltingsEllipticThetaNorm_continuous {τ : ℂ} (hτ : 0 < τ.im) :
    Continuous (faltingsEllipticThetaNorm τ) := by
  have hθ : Continuous fun z : ℂ => jacobiTheta₂ z τ :=
    continuous_iff_continuousAt.2 fun z => (differentiableAt_jacobiTheta₂_fst z hτ).continuousAt
  unfold faltingsEllipticThetaNorm
  fun_prop

theorem faltingsEllipticTorusGreen_measurable {τ : ℂ} (hτ : 0 < τ.im) :
    Measurable (faltingsEllipticTorusGreen τ) := by
  unfold faltingsEllipticTorusGreen
  exact (Real.measurable_log.comp ((faltingsEllipticThetaNorm_continuous hτ).comp
    (continuous_add_right _)).measurable).sub_const _

/-- `g_τ` is continuous on every horizontal line `Im z = tb`, `0 < t < 1`. -/
theorem faltingsEllipticTorusGreen_continuous_line {τ : ℂ} (hτ : 0 < τ.im) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    Continuous fun s : ℝ => faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) := by
  unfold faltingsEllipticTorusGreen
  refine Continuous.sub (Continuous.log ?_ fun s => ?_) continuous_const
  · exact (faltingsEllipticThetaNorm_continuous hτ).comp (by fun_prop)
  · refine (faltingsEllipticThetaNorm_pos hτ ?_).ne'
    rw [add_comm]
    refine faltingsElliptic_theta_odd_ne_zero hτ fun j k h => ?_
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
      Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero] at him
    have htk : t = k := mul_right_cancel₀ hτ.ne' him
    have h0 : (0 : ℤ) < k := by exact_mod_cast htk ▸ ht0
    have h1 : k < (1 : ℤ) := by exact_mod_cast htk ▸ ht1
    omega

/-- `g_τ` is bounded above on the closed parallelogram. -/
theorem faltingsEllipticTorusGreen_bddAbove {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ) ≤ M := by
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * τ + (1 + τ) / 2) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (faltingsEllipticThetaNorm_continuous hτ).continuousOn
  refine ⟨max (Real.log (max C 1)) 0 - Real.log (faltingsEllipticEtaNorm τ) +
    |Real.log (faltingsEllipticEtaNorm τ)|, by
      have := le_max_right (Real.log (max C 1)) 0
      have := le_abs_self (Real.log (faltingsEllipticEtaNorm τ))
      linarith, fun s t hs ht => ?_⟩
  have hmem : (s : ℂ) + t * τ + (1 + τ) / 2 ∈ K := ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  have hb := hC _ hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (faltingsEllipticThetaNorm_nonneg hτ.le _)] at hb
  unfold faltingsEllipticTorusGreen
  have hlog : Real.log (faltingsEllipticThetaNorm τ ((s : ℂ) + t * τ + (1 + τ) / 2)) ≤
      max (Real.log (max C 1)) 0 := by
    rcases (faltingsEllipticThetaNorm_nonneg hτ.le ((s : ℂ) + t * τ + (1 + τ) / 2)).eq_or_lt
      with h | h
    · rw [← h, Real.log_zero]; exact le_max_right _ _
    · exact (Real.log_le_log h (hb.trans (le_max_left _ _))).trans (le_max_left _ _)
  have := abs_nonneg (Real.log (faltingsEllipticEtaNorm τ))
  linarith

/-- The pulled-back integrand on the product `(s, t)`. -/
def faltingsEllipticTorusGreenST (τ : ℂ) (p : ℝ × ℝ) : ℝ :=
  faltingsEllipticTorusGreen τ ((p.1 : ℂ) + p.2 * τ)

theorem faltingsEllipticTorusGreenST_measurable {τ : ℂ} (hτ : 0 < τ.im) :
    Measurable (faltingsEllipticTorusGreenST τ) :=
  (faltingsEllipticTorusGreen_measurable hτ).comp (by fun_prop)

/-- The unit-interval measure. -/
abbrev faltingsEllipticUnitMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

theorem faltingsElliptic_ae_Ioo :
    ∀ᵐ t ∂faltingsEllipticUnitMeasure, t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := Measure.ae_ne volume 1
  filter_upwards [h1] with t ht h
  exact ⟨h.1, lt_of_le_of_ne h.2 ht⟩

theorem faltingsEllipticTorusGreenST_integrable_line {τ : ℂ} (hτ : 0 < τ.im) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun s => faltingsEllipticTorusGreenST τ (s, t)) faltingsEllipticUnitMeasure :=
  ((faltingsEllipticTorusGreen_continuous_line hτ ht.1 ht.2).continuousOn.integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

theorem faltingsEllipticTorusGreenST_line_integral {τ : ℂ} (hτ : 0 < τ.im) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ s, faltingsEllipticTorusGreenST τ (s, t) ∂faltingsEllipticUnitMeasure =
      -π * τ.im * (t ^ 2 - t + 1 / 6) := by
  rw [← faltingsEllipticTorusGreen_horizontal_average hτ ht.1 ht.2,
    intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- **Integrability** of `g_τ` on the unit square (hence on `P`). -/
theorem faltingsEllipticTorusGreen_integrable_prod {τ : ℂ} (hτ : 0 < τ.im) :
    Integrable (faltingsEllipticTorusGreenST τ)
      (faltingsEllipticUnitMeasure.prod faltingsEllipticUnitMeasure) := by
  obtain ⟨M, hM0, hM⟩ := faltingsEllipticTorusGreen_bddAbove hτ
  have hmeas := faltingsEllipticTorusGreenST_measurable hτ
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [faltingsElliptic_ae_Ioo] with t ht
    exact faltingsEllipticTorusGreenST_integrable_line hτ ht
  · refine Integrable.mono' (integrable_const (2 * M + π * τ.im)) ?_ ?_
    · exact (hmeas.norm.stronglyMeasurable.integral_prod_left' (μ := faltingsEllipticUnitMeasure)
        ).aestronglyMeasurable
    · filter_upwards [faltingsElliptic_ae_Ioo] with t ht
      have hint := faltingsEllipticTorusGreenST_integrable_line hτ ht
      have hbound : ∀ᵐ s ∂faltingsEllipticUnitMeasure,
          ‖faltingsEllipticTorusGreenST τ (s, t)‖ ≤
            2 * M - faltingsEllipticTorusGreenST τ (s, t) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs => ?_
        have := hM s t (Set.Ioc_subset_Icc_self hs) (Set.Ioo_subset_Icc_self ht)
        rw [Real.norm_eq_abs]
        unfold faltingsEllipticTorusGreenST
        rcases abs_cases (faltingsEllipticTorusGreen τ ((s : ℂ) + t * τ)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith
      have h1 : ∫ s, ‖faltingsEllipticTorusGreenST τ (s, t)‖ ∂faltingsEllipticUnitMeasure ≤
          ∫ s, (2 * M - faltingsEllipticTorusGreenST τ (s, t)) ∂faltingsEllipticUnitMeasure :=
        integral_mono_ae hint.norm ((integrable_const _).sub hint) hbound
      rw [integral_sub (integrable_const _) hint, faltingsEllipticTorusGreenST_line_integral hτ ht]
        at h1
      simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero,
        max_eq_left zero_le_one, smul_eq_mul, one_mul] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s => norm_nonneg _)]
      have ht2 : t ^ 2 - t + 1 / 6 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hpb : 0 < π * τ.im := mul_pos Real.pi_pos hτ
      have := mul_le_mul_of_nonneg_left ht2 hpb.le
      nlinarith

/-- `∫∫_{(0,1]²} g_τ(s + tτ) ds dt = 0`. -/
theorem faltingsEllipticTorusGreen_integral_prod {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ p, faltingsEllipticTorusGreenST τ p
      ∂(faltingsEllipticUnitMeasure.prod faltingsEllipticUnitMeasure) = 0 := by
  rw [integral_prod_symm _ (faltingsEllipticTorusGreen_integrable_prod hτ)]
  have h : ∀ᵐ t ∂faltingsEllipticUnitMeasure,
      ∫ s, faltingsEllipticTorusGreenST τ (s, t) ∂faltingsEllipticUnitMeasure =
        -π * τ.im * (t ^ 2 - t + 1 / 6) := by
    filter_upwards [faltingsElliptic_ae_Ioo] with t ht
    exact faltingsEllipticTorusGreenST_line_integral hτ ht
  rw [integral_congr_ae h, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num [integral_pow]

/-- `∫_{(0,1]²} g_τ(x₀ + x₁τ) dx = 0` (cube form). -/
theorem faltingsEllipticTorusGreen_integral_cube {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ x, faltingsEllipticTorusGreen τ ((x 0 : ℂ) + (x 1 : ℂ) * τ)
      ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) = 0 := by
  have hmp := MeasureTheory.measurePreserving_finTwoArrow faltingsEllipticUnitMeasure
  have h := hmp.integral_comp' (g := faltingsEllipticTorusGreenST τ)
  rw [← faltingsEllipticTorusGreen_integral_prod hτ, ← h]
  rfl

/-- **E07 normalization**: `∫_P g_τ dx dy / b = 0` — so `c = -log‖η‖(τ)` (p. 418). -/
theorem faltingsEllipticTorusGreen_integral_eq_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ z in faltingsEllipticParallelogram τ, faltingsEllipticTorusGreen τ z = 0 := by
  have h := faltingsElliptic_integral_parallelogram hτ
    (fun z => (faltingsEllipticTorusGreen τ z : ℂ))
  rw [show (∫ x, (faltingsEllipticTorusGreen τ ((x 0 : ℂ) + (x 1 : ℂ) * τ) : ℂ)
      ∂(ArithCoh.Theta.cubeMeasure (Fin 2))) = 0 by
    rw [integral_complex_ofReal, faltingsEllipticTorusGreen_integral_cube hτ,
      Complex.ofReal_zero]] at h
  rw [integral_complex_ofReal] at h
  have hb : (1 / τ.im) ≠ 0 := by positivity
  have := (smul_eq_zero.1 h).resolve_left hb
  exact_mod_cast this

/-! ### The printed Fourier expansion (p. 418), recorded as a named statement -/

/-- **p. 418, as printed** (with the AUDIT `y/b`): for `z = x + iy ∉ ⟨1, τ⟩`,
`g(0, z) = -Σ_m Σ'_n b · exp(-2πim(x - ya/b) - 2πiny/b) / (2π |n - mτ|²)`, the series summed as
`lim_{M → ∞} Σ_{|m| ≤ M} Σ'_{n}` (conditionally convergent; `Σ'` omits `n = 0` when `m = 0`).
Not proved here: the normalization it is used for on p. 418 (`c = -log‖η‖`) is proved directly
(`faltingsEllipticTorusGreen_integral_eq_zero`), and the half-period identity it is summed to is
`faltingsEllipticTorusGreen_halfPeriods`. -/
def FaltingsEllipticPrintedGreenExpansion (τ : ℂ) : Prop :=
  ∀ z : ℂ, (∀ j k : ℤ, z ≠ j + k * τ) →
    Tendsto (fun M : ℕ => -∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        ∑' n : ℤ, if m = 0 ∧ n = 0 then (0 : ℂ) else
          (τ.im : ℂ) * cexp (-(2 * π * I * ((m : ℂ) * ((z.re - z.im * τ.re / τ.im : ℝ) : ℂ) +
            (n : ℂ) * ((z.im / τ.im : ℝ) : ℂ)))) /
            (2 * π * ((‖(n : ℂ) - (m : ℂ) * τ‖ ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (faltingsEllipticTorusGreen τ z : ℂ))

end ArithCoh.Faltings.Elliptic
