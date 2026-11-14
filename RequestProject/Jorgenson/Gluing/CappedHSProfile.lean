module

public import RequestProject.Jorgenson.Gluing.OutsideHS

/-!
# The two-sided test profile (B6 / T2)

On the full form the cut circle has a flat collar on **both** sides, and the Dirichlet test
section must be smooth across the circle. We use the profile

  `g(y) = c · β(y) · exp(−κ (√((y − x₀)² + ε²) − ε))`   (`twoProf`)

(`β` a bump equal to `1` near `x₀`, `ε > 0`), a smoothing of the two-sided minimizer
`c e^{−κ|y−x₀|}`. For profiles vanishing at both ends the mode energy is
`¼ ∫ (|g'|² + κ²|g|²)` (`modeEnergy_eq_of_vanish`, the twist cross term integrates to `0`), and

* `modeEnergy_twoProf_le`:
  `modeEnergy ν μ L g g' ≤ ¼ |c|² e^{2κε} (2κ + L (M² + 2κM) e^{−κR/2})`,

`M` a bound for `β'` and `R/4` the radius on which `β ≡ 1`. Letting `ε → 0` gives the sharp
two-sided Dirichlet bound `¼|c|² (2κ + exponentially small)`.
-/

@[expose] public noncomputable section

open scoped Real Topology Interval InnerProductSpace ContDiff
open Set MeasureTheory Filter intervalIntegral

namespace ArithCoh.Jorgenson.Gluing.CappedHS

open ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The mode energy of a profile vanishing at both ends -/

theorem modeEnergy_pointwise (z w : ℂ) (ν μ κ : ℝ) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ) :
    1 / 4 * ‖z - (ν : ℂ) * w‖ ^ 2 + μ * ‖w‖ ^ 2 =
      1 / 4 * (‖z‖ ^ 2 + κ ^ 2 * ‖w‖ ^ 2) - 1 / 4 * ν * (2 * ⟪w, z⟫_ℝ) := by
  have e : ⟪w, z⟫_ℝ = w.re * z.re + w.im * z.im := by
    simp [Complex.inner]; ring
  rw [e, hκ]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Mode energy of a profile vanishing at both ends**: `¼ ∫ (|g'|² + κ²|g|²)`. -/
theorem modeEnergy_eq_of_vanish {ν μ L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L))
    (h0 : g 0 = 0) (hL0 : g L = 0) :
    modeEnergy ν μ L g g' = 1 / 4 * ∫ t in (0 : ℝ)..L, (‖g' t‖ ^ 2 + κ ^ 2 * ‖g t‖ ^ 2) := by
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL
  have hgc : ContinuousOn g (Icc 0 L) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hii : ∀ {k : ℝ → ℝ}, ContinuousOn k (Icc 0 L) → IntervalIntegrable k volume 0 L :=
    fun hk => ContinuousOn.intervalIntegrable (by rw [hu]; exact hk)
  have cA : ContinuousOn (fun t => ‖g' t - (ν : ℂ) * g t‖ ^ 2) (Icc 0 L) :=
    ((hg'.sub (continuousOn_const.mul hgc)).norm).pow 2
  have cB : ContinuousOn (fun t => ‖g t‖ ^ 2) (Icc 0 L) := hgc.norm.pow 2
  have cC : ContinuousOn (fun t => ‖g' t‖ ^ 2 + κ ^ 2 * ‖g t‖ ^ 2) (Icc 0 L) :=
    (hg'.norm.pow 2).add (continuousOn_const.mul cB)
  have cD : ContinuousOn (fun t => 2 * ⟪g t, g' t⟫_ℝ) (Icc 0 L) :=
    continuousOn_const.mul (hgc.inner hg')
  have hF : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => ‖g t‖ ^ 2) (2 * ⟪g t, g' t⟫_ℝ) t := by
    intro t ht
    rw [hu] at ht
    exact (hg t ht).norm_sq
  have hFTC := integral_eq_sub_of_hasDerivAt hF (hii cD)
  rw [h0, hL0, norm_zero] at hFTC
  calc modeEnergy ν μ L g g'
      = ∫ t in (0 : ℝ)..L, (1 / 4 * ‖g' t - (ν : ℂ) * g t‖ ^ 2 + μ * ‖g t‖ ^ 2) := by
        unfold modeEnergy
        rw [integral_add ((hii cA).const_mul _) ((hii cB).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..L, (1 / 4 * (‖g' t‖ ^ 2 + κ ^ 2 * ‖g t‖ ^ 2) -
          1 / 4 * ν * (2 * ⟪g t, g' t⟫_ℝ)) := by
        refine integral_congr fun t _ => ?_
        exact modeEnergy_pointwise (g' t) (g t) ν μ κ hκ
    _ = _ := by
        rw [integral_sub ((hii cC).const_mul _) ((hii cD).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC]
        ring

/-! ### The smoothed distance -/

section Profile

variable {ε x₀ : ℝ}

theorem sqrtD_sq_pos (hε : 0 < ε) (y : ℝ) : 0 < (y - x₀) ^ 2 + ε ^ 2 := by positivity

theorem sqrtD_pos (hε : 0 < ε) (y : ℝ) : 0 < Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.mpr (sqrtD_sq_pos hε y)

theorem abs_le_sqrtD (y : ℝ) : |y - x₀| ≤ Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

theorem sqrtD_le (hε : 0 < ε) (y : ℝ) : Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) ≤ |y - x₀| + ε := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (y - x₀), sq_abs (y - x₀)]

theorem hasDerivAt_sqrtD (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fun y => Real.sqrt ((y - x₀) ^ 2 + ε ^ 2))
      ((y - x₀) / Real.sqrt ((y - x₀) ^ 2 + ε ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y - x₀) ^ 2 + ε ^ 2) (2 * (y - x₀)) y := by
    have := ((hasDerivAt_id y).sub_const x₀).pow 2
    simpa using this.add_const (ε ^ 2)
  have := h1.sqrt (sqrtD_sq_pos hε y).ne'
  convert this using 1
  have := sqrtD_pos (x₀ := x₀) hε y
  field_simp

theorem abs_ratio_le (hε : 0 < ε) (y : ℝ) :
    |(y - x₀) / Real.sqrt ((y - x₀) ^ 2 + ε ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sqrtD_pos hε y), div_le_one (sqrtD_pos hε y)]
  exact abs_le_sqrtD y

theorem contDiff_sqrtD (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun y : ℝ => Real.sqrt ((y - x₀) ^ 2 + ε ^ 2)) :=
  ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const)).sqrt
    fun y => (sqrtD_sq_pos hε y).ne'

/-- The real core `β(y) e^{−κ(√((y−x₀)²+ε²) − ε)}`. -/
def twoCore (β : ℝ → ℝ) (κ ε x₀ y : ℝ) : ℝ :=
  β y * Real.exp (-(κ * (Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) - ε)))

/-- **The two-sided test profile** `c · β(y) e^{−κ(√((y−x₀)²+ε²) − ε)}`. -/
def twoProf (cc : ℂ) (β : ℝ → ℝ) (κ ε x₀ y : ℝ) : ℂ := cc * ((twoCore β κ ε x₀ y : ℝ) : ℂ)

variable {β : ℝ → ℝ} {κ : ℝ}

theorem contDiff_twoCore (hβ : ContDiff ℝ ∞ β) (hε : 0 < ε) :
    ContDiff ℝ ∞ (twoCore β κ ε x₀) :=
  hβ.mul (Real.contDiff_exp.comp ((contDiff_const.mul
    ((contDiff_sqrtD (x₀ := x₀) hε).sub contDiff_const)).neg))

theorem contDiff_twoProf (cc : ℂ) (hβ : ContDiff ℝ ∞ β) (hε : 0 < ε) :
    ContDiff ℝ ∞ (twoProf cc β κ ε x₀) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_twoCore hβ hε))

/-- The derivative of the core. -/
def twoCore' (β : ℝ → ℝ) (κ ε x₀ y : ℝ) : ℝ :=
  Real.exp (-(κ * (Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) - ε))) *
    (deriv β y - κ * β y * ((y - x₀) / Real.sqrt ((y - x₀) ^ 2 + ε ^ 2)))

theorem hasDerivAt_twoCore (hβ : ContDiff ℝ ∞ β) (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (twoCore β κ ε x₀) (twoCore' β κ ε x₀ y) y := by
  have hβd : HasDerivAt β (deriv β y) y := (hβ.differentiable (by simp) y).hasDerivAt
  have he : HasDerivAt (fun y => Real.exp (-(κ * (Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) - ε))))
      (Real.exp (-(κ * (Real.sqrt ((y - x₀) ^ 2 + ε ^ 2) - ε))) *
        (-(κ * ((y - x₀) / Real.sqrt ((y - x₀) ^ 2 + ε ^ 2))))) y :=
    ((((hasDerivAt_sqrtD (x₀ := x₀) hε y).sub_const ε).const_mul κ).neg).exp
  convert hβd.mul he using 1
  unfold twoCore'; ring

theorem hasDerivAt_twoProf (cc : ℂ) (hβ : ContDiff ℝ ∞ β) (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (twoProf cc β κ ε x₀) (cc * ((twoCore' β κ ε x₀ y : ℝ) : ℂ)) y :=
  ((hasDerivAt_twoCore hβ hε y).ofReal_comp).const_mul cc

theorem deriv_twoProf (cc : ℂ) (hβ : ContDiff ℝ ∞ β) (hε : 0 < ε) (y : ℝ) :
    deriv (twoProf cc β κ ε x₀) y = cc * ((twoCore' β κ ε x₀ y : ℝ) : ℂ) :=
  (hasDerivAt_twoProf cc hβ hε y).deriv

theorem twoProf_center (cc : ℂ) (hε : 0 ≤ ε) (hβ : β x₀ = 1) :
    twoProf cc β κ ε x₀ x₀ = cc := by
  simp [twoProf, twoCore, hβ, Real.sqrt_sq hε]

theorem twoProf_eq_zero (cc : ℂ) {y : ℝ} (h : β y = 0) : twoProf cc β κ ε x₀ y = 0 := by
  simp [twoProf, twoCore, h]

/-- **Pointwise bound for the core.** -/
theorem twoCore_bound {M R : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hM0 : 0 ≤ M) {y : ℝ}
    (hβ0 : 0 ≤ β y) (hβ1 : β y ≤ 1) (hM : |deriv β y| ≤ M)
    (hflat : |y - x₀| < R / 4 → deriv β y = 0) :
    twoCore' β κ ε x₀ y ^ 2 + κ ^ 2 * twoCore β κ ε x₀ y ^ 2 ≤
      Real.exp (2 * κ * ε) *
        (2 * κ ^ 2 * Real.exp (-(2 * κ * |y - x₀|)) +
          (M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2))) := by
  set D := Real.sqrt ((y - x₀) ^ 2 + ε ^ 2)
  set E := Real.exp (-(κ * (D - ε)))
  set r := (y - x₀) / D
  set b' := deriv β y
  have hE : 0 < E := Real.exp_pos _
  have hr : |r| ≤ 1 := abs_ratio_le hε y
  have hr2 : r ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  have hD : |y - x₀| ≤ D := abs_le_sqrtD y
  have hE2 : E ^ 2 ≤ Real.exp (2 * κ * ε) * Real.exp (-(2 * κ * |y - x₀|)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have hcore : twoCore' β κ ε x₀ y ^ 2 + κ ^ 2 * twoCore β κ ε x₀ y ^ 2 =
      E ^ 2 * ((b' - κ * β y * r) ^ 2 + κ ^ 2 * β y ^ 2) := by
    simp only [twoCore', twoCore]; ring
  rw [hcore]
  have k1 : -(2 * κ * β y * b' * r) ≤ 2 * κ * |b'| := by
    have : |β y * r| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hβ0]
      calc β y * |r| ≤ 1 * 1 := mul_le_mul hβ1 hr (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : -(b' * (β y * r)) ≤ |b'| := by
      have := neg_abs_le (b' * (β y * r))
      have h3 : |b' * (β y * r)| ≤ |b'| := by
        rw [abs_mul]; nlinarith [abs_nonneg b']
      linarith [neg_le_abs (b' * (β y * r))]
    nlinarith
  have k2 : κ ^ 2 * β y ^ 2 * r ^ 2 ≤ κ ^ 2 := by
    have : β y ^ 2 ≤ 1 := by nlinarith
    have h1 : β y ^ 2 * r ^ 2 ≤ 1 := by nlinarith [sq_nonneg (β y), sq_nonneg r]
    nlinarith [sq_nonneg κ]
  have k3 : κ ^ 2 * β y ^ 2 ≤ κ ^ 2 := by
    have : β y ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg κ]
  have hexp : (b' - κ * β y * r) ^ 2 + κ ^ 2 * β y ^ 2 =
      b' ^ 2 - 2 * κ * β y * b' * r + κ ^ 2 * β y ^ 2 * r ^ 2 + κ ^ 2 * β y ^ 2 := by ring
  have hmain : (b' - κ * β y * r) ^ 2 + κ ^ 2 * β y ^ 2 ≤ 2 * κ ^ 2 + (b' ^ 2 + 2 * κ * |b'|) := by
    rw [hexp]; linarith
  have hsec : E ^ 2 * (b' ^ 2 + 2 * κ * |b'|) ≤
      Real.exp (2 * κ * ε) * ((M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2))) := by
    by_cases hy : |y - x₀| < R / 4
    · rw [hflat hy]
      simp only [abs_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      positivity
    · push_neg at hy
      have hb2 : b' ^ 2 + 2 * κ * |b'| ≤ M ^ 2 + 2 * κ * M := by
        have : b' ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM 2
        nlinarith
      have he : Real.exp (-(2 * κ * |y - x₀|)) ≤ Real.exp (-(κ * R / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hE2' : E ^ 2 ≤ Real.exp (2 * κ * ε) * Real.exp (-(κ * R / 2)) :=
        hE2.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      calc E ^ 2 * (b' ^ 2 + 2 * κ * |b'|)
          ≤ (Real.exp (2 * κ * ε) * Real.exp (-(κ * R / 2))) * (M ^ 2 + 2 * κ * M) :=
            mul_le_mul hE2' hb2 (by positivity) (by positivity)
        _ = _ := by ring
  calc E ^ 2 * ((b' - κ * β y * r) ^ 2 + κ ^ 2 * β y ^ 2)
      ≤ E ^ 2 * (2 * κ ^ 2 + (b' ^ 2 + 2 * κ * |b'|)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = E ^ 2 * (2 * κ ^ 2) + E ^ 2 * (b' ^ 2 + 2 * κ * |b'|) := by ring
    _ ≤ Real.exp (2 * κ * ε) * Real.exp (-(2 * κ * |y - x₀|)) * (2 * κ ^ 2) +
        Real.exp (2 * κ * ε) * ((M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2))) :=
        add_le_add (mul_le_mul_of_nonneg_right hE2 (by positivity)) hsec
    _ = _ := by ring

end Profile

/-! ### The exponential integral -/

theorem integral_exp_abs_le {κ x₀ L : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ x₀) (hL : x₀ ≤ L) :
    ∫ y in (0 : ℝ)..L, Real.exp (-(2 * κ * |y - x₀|)) ≤ 1 / κ := by
  have hc : Continuous fun y : ℝ => Real.exp (-(2 * κ * |y - x₀|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x₀)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ y in (0 : ℝ)..x₀, Real.exp (-(2 * κ * |y - x₀|)) =
      ∫ y in (0 : ℝ)..x₀, Real.exp (2 * κ * (y - x₀)) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le h0] at hy
    rw [abs_of_nonpos (by linarith [hy.2])]; congr 1; ring
  have e2 : ∫ y in x₀..L, Real.exp (-(2 * κ * |y - x₀|)) =
      ∫ y in x₀..L, Real.exp (-(2 * κ * (y - x₀))) := by
    refine integral_congr fun y hy => ?_
    rw [uIcc_of_le hL] at hy
    rw [abs_of_nonneg (by linarith [hy.1])]
  have d1 : ∀ y ∈ uIcc 0 x₀, HasDerivAt (fun y => Real.exp (2 * κ * (y - x₀)) / (2 * κ))
      (Real.exp (2 * κ * (y - x₀))) y := by
    intro y _
    have h1 : HasDerivAt (fun y => 2 * κ * (y - x₀)) (2 * κ) y := by
      simpa using ((hasDerivAt_id y).sub_const x₀).const_mul (2 * κ)
    have := (h1.exp).div_const (2 * κ)
    convert this using 1
    field_simp
  have d2 : ∀ y ∈ uIcc x₀ L, HasDerivAt (fun y => -(Real.exp (-(2 * κ * (y - x₀)))) / (2 * κ))
      (Real.exp (-(2 * κ * (y - x₀)))) y := by
    intro y _
    have h1 : HasDerivAt (fun y => -(2 * κ * (y - x₀))) (-(2 * κ)) y := by
      simpa using (((hasDerivAt_id y).sub_const x₀).const_mul (2 * κ)).neg
    have := ((h1.exp).neg).div_const (2 * κ)
    convert this using 1
    field_simp
  rw [e1, e2, integral_eq_sub_of_hasDerivAt d1 (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_eq_sub_of_hasDerivAt d2 (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, neg_zero]
  have p1 := Real.exp_pos (2 * κ * (0 - x₀))
  have p2 := Real.exp_pos (-(2 * κ * (L - x₀)))
  have : 1 / κ = 1 / (2 * κ) + 1 / (2 * κ) := by field_simp; ring
  rw [this]
  have h2k : 0 < 2 * κ := by positivity
  have a1 : (1 : ℝ) / (2 * κ) - Real.exp (2 * κ * (0 - x₀)) / (2 * κ) ≤ 1 / (2 * κ) := by
    have : 0 ≤ Real.exp (2 * κ * (0 - x₀)) / (2 * κ) := by positivity
    linarith
  have a2 : -Real.exp (-(2 * κ * (L - x₀))) / (2 * κ) - -1 / (2 * κ) ≤ 1 / (2 * κ) := by
    have : 0 ≤ Real.exp (-(2 * κ * (L - x₀))) / (2 * κ) := by positivity
    rw [neg_div, neg_div]; linarith
  linarith

/-! ### The energy bound -/

/-- **Mode energy of the two-sided profile.** -/
theorem modeEnergy_twoProf_le {ν μ L κ ε x₀ M R : ℝ} (cc : ℂ) {β : ℝ → ℝ}
    (hβs : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1) (hM : ∀ y ∈ Icc 0 L, |deriv β y| ≤ M)
    (hflat : ∀ y, |y - x₀| < R / 4 → deriv β y = 0) (hβ0 : β 0 = 0) (hβL : β L = 0)
    (hx0 : 0 ≤ x₀) (hxL : x₀ ≤ L) (hκ : 0 < κ) (hκ2 : κ ^ 2 = ν ^ 2 + 4 * μ) (hε : 0 < ε)
    (hM0 : 0 ≤ M) :
    modeEnergy ν μ L (twoProf cc β κ ε x₀) (deriv (twoProf cc β κ ε x₀)) ≤
      1 / 4 * ‖cc‖ ^ 2 * Real.exp (2 * κ * ε) *
        (2 * κ + L * ((M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2)))) := by
  have hL : 0 ≤ L := hx0.trans hxL
  have hg : ∀ t ∈ Icc 0 L, HasDerivAt (twoProf cc β κ ε x₀) (deriv (twoProf cc β κ ε x₀) t) t :=
    fun t _ => ((contDiff_twoProf cc hβs hε).differentiable (by simp) t).hasDerivAt
  have hg' : ContinuousOn (deriv (twoProf cc β κ ε x₀)) (Icc 0 L) :=
    ((contDiff_twoProf cc hβs hε).continuous_deriv (by simp)).continuousOn
  rw [modeEnergy_eq_of_vanish hL hκ2 hg hg' (twoProf_eq_zero cc hβ0) (twoProf_eq_zero cc hβL)]
  have hpt : ∀ t ∈ Icc 0 L, ‖deriv (twoProf cc β κ ε x₀) t‖ ^ 2 +
      κ ^ 2 * ‖twoProf cc β κ ε x₀ t‖ ^ 2 ≤
      ‖cc‖ ^ 2 * (Real.exp (2 * κ * ε) * (2 * κ ^ 2 * Real.exp (-(2 * κ * |t - x₀|)) +
        (M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2)))) := by
    intro t ht
    rw [deriv_twoProf cc hβs hε, twoProf, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have := twoCore_bound (β := β) (x₀ := x₀) (M := M) (R := R) hκ hε hM0 (hβ01 t).1 (hβ01 t).2
      (hM t ht) (hflat t)
    calc ‖cc‖ ^ 2 * twoCore' β κ ε x₀ t ^ 2 + κ ^ 2 * (‖cc‖ ^ 2 * twoCore β κ ε x₀ t ^ 2)
        = ‖cc‖ ^ 2 * (twoCore' β κ ε x₀ t ^ 2 + κ ^ 2 * twoCore β κ ε x₀ t ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hcont : Continuous fun t => ‖deriv (twoProf cc β κ ε x₀) t‖ ^ 2 +
      κ ^ 2 * ‖twoProf cc β κ ε x₀ t‖ ^ 2 :=
    (((contDiff_twoProf cc hβs hε).continuous_deriv (by simp)).norm.pow 2).add
      (continuous_const.mul ((contDiff_twoProf cc hβs hε).continuous.norm.pow 2))
  have hc2 : Continuous fun t : ℝ => ‖cc‖ ^ 2 * (Real.exp (2 * κ * ε) *
      (2 * κ ^ 2 * Real.exp (-(2 * κ * |t - x₀|)) +
        (M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2)))) := by fun_prop
  have hI := intervalIntegral.integral_mono_on (μ := volume) hL
    (hcont.intervalIntegrable 0 L) (hc2.intervalIntegrable 0 L) hpt
  have hE := integral_exp_abs_le hκ hx0 hxL
  set e2 := Real.exp (2 * κ * ε)
  set K := (M ^ 2 + 2 * κ * M) * Real.exp (-(κ * R / 2))
  have hc3 : Continuous fun t : ℝ => Real.exp (-(2 * κ * |t - x₀|)) := by fun_prop
  have hval : ∫ t in (0 : ℝ)..L, ‖cc‖ ^ 2 * (e2 *
      (2 * κ ^ 2 * Real.exp (-(2 * κ * |t - x₀|)) + K)) =
      (‖cc‖ ^ 2 * e2 * (2 * κ ^ 2)) * (∫ t in (0 : ℝ)..L, Real.exp (-(2 * κ * |t - x₀|))) +
        L * (‖cc‖ ^ 2 * e2 * K) := by
    have : (fun t : ℝ => ‖cc‖ ^ 2 * (e2 * (2 * κ ^ 2 * Real.exp (-(2 * κ * |t - x₀|)) + K))) =
        fun t => (‖cc‖ ^ 2 * e2 * (2 * κ ^ 2)) * Real.exp (-(2 * κ * |t - x₀|)) +
          ‖cc‖ ^ 2 * e2 * K := by
      funext t; ring
    rw [this, intervalIntegral.integral_add ((hc3.intervalIntegrable _ _).const_mul _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hval] at hI
  have hA : 0 ≤ ‖cc‖ ^ 2 * e2 * (2 * κ ^ 2) := by positivity
  have hk := mul_le_mul_of_nonneg_left hE hA
  have hk' : ‖cc‖ ^ 2 * e2 * (2 * κ ^ 2) * (1 / κ) = ‖cc‖ ^ 2 * e2 * (2 * κ) := by
    field_simp
  have : 1 / 4 * ∫ t in (0 : ℝ)..L, (‖deriv (twoProf cc β κ ε x₀) t‖ ^ 2 +
      κ ^ 2 * ‖twoProf cc β κ ε x₀ t‖ ^ 2) ≤
      1 / 4 * (‖cc‖ ^ 2 * e2 * (2 * κ) + L * (‖cc‖ ^ 2 * e2 * K)) := by
    have := mul_le_mul_of_nonneg_left (hI.trans (add_le_add_left (hk.trans (le_of_eq hk')) _))
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith
  refine this.trans (le_of_eq ?_)
  ring

end ArithCoh.Jorgenson.Gluing.CappedHS
