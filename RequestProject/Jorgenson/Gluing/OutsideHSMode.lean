module

public import RequestProject.Jorgenson.Gluing.CollarDtNFourier

/-!
# One-sided collar modes: the calibration identity (gluing route, B6 / `hdd`, T1)

For a mode profile `g` on `[0, L]` with twist frequency `ν` and spectral parameter `μ > 0`
(`κ² = ν² + 4μ`), the mode energy `modeEnergy ν μ L g g' = ¼ ∫ |g' − νg|² + μ ∫ |g|²` admits, for
every real **Riccati calibration** `p` with `p' = κ² − (ν + p)²`, the exact identity
(`modeEnergy_eq_calib`)

  `modeEnergy = ¼ (p(L) |g(L)|² − p(0) |g(0)|²) + ¼ ∫₀ᴸ |g' − (ν + p) g|²`.

Instances (one Dirichlet end, one free end):
* `calibP κ ν C t = κ − ν − 2κ/(C e^{2κt} + 1)` solves the Riccati equation (`calibP_ode`);
  with `C = A = (κ+ν)/(κ−ν)` it vanishes at `0`, giving the **free-left-end lower bound**
  `modeEnergy_ge_right`: `¼ lowR · |g(L)|² ≤ modeEnergy`; with `C = A e^{−2κL}` it vanishes at
  `L`, giving `modeEnergy_ge_left`: `¼ lowL · |g(0)|² ≤ modeEnergy`;
* the constant calibrations `κ − ν`, `−κ − ν` give the **Dirichlet test identities**
  `modeEnergy_eq_const_right`, `modeEnergy_eq_const_left`.
* Scalar bounds: `lowR ≥ κ − ν − 3/(μ L⁴ κ)`, `lowL ≥ κ + ν − 3/(μ L⁴ κ)`.
-/

@[expose] public noncomputable section

open scoped Real Topology Interval InnerProductSpace
open Set MeasureTheory Filter intervalIntegral

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The calibration identity -/

theorem calib_pointwise (z w : ℂ) (a b μ κ : ℝ) (hκ : κ ^ 2 = a ^ 2 + 4 * μ) :
    1 / 4 * ‖z - (a : ℂ) * w‖ ^ 2 + μ * ‖w‖ ^ 2 =
      1 / 4 * ((κ ^ 2 - (a + b) ^ 2) * ‖w‖ ^ 2 + b * (2 * ⟪w, z⟫_ℝ)) +
        1 / 4 * ‖z - ((a + b : ℝ) : ℂ) * w‖ ^ 2 := by
  have e : ⟪w, z⟫_ℝ = w.re * z.re + w.im * z.im := by
    simp [Complex.inner]; ring
  rw [e, hκ]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The calibration identity** for the mode energy. -/
theorem modeEnergy_eq_calib {ν μ L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L))
    {p p' : ℝ → ℝ} (hp : ∀ t ∈ Icc 0 L, HasDerivAt p (p' t) t) (hp' : ContinuousOn p' (Icc 0 L))
    (hode : ∀ t ∈ Icc 0 L, p' t = κ ^ 2 - (ν + p t) ^ 2) :
    modeEnergy ν μ L g g' = 1 / 4 * (p L * ‖g L‖ ^ 2 - p 0 * ‖g 0‖ ^ 2) +
      1 / 4 * ∫ t in (0 : ℝ)..L, ‖g' t - ((ν + p t : ℝ) : ℂ) * g t‖ ^ 2 := by
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL
  have hgc : ContinuousOn g (Icc 0 L) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc 0 L) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  set F' : ℝ → ℝ := fun t => p' t * ‖g t‖ ^ 2 + p t * (2 * ⟪g t, g' t⟫_ℝ) with hF'
  have hF : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => p t * ‖g t‖ ^ 2) (F' t) t := by
    intro t ht
    rw [hu] at ht
    exact (hp t ht).mul (hg t ht).norm_sq
  have hii : ∀ {k : ℝ → ℝ}, ContinuousOn k (Icc 0 L) → IntervalIntegrable k volume 0 L :=
    fun hk => ContinuousOn.intervalIntegrable (by rw [hu]; exact hk)
  have cA : ContinuousOn (fun t => ‖g' t - (ν : ℂ) * g t‖ ^ 2) (Icc 0 L) :=
    ((hg'.sub (continuousOn_const.mul hgc)).norm).pow 2
  have cB : ContinuousOn (fun t => ‖g t‖ ^ 2) (Icc 0 L) := hgc.norm.pow 2
  have cC : ContinuousOn (fun t => ‖g' t - ((ν + p t : ℝ) : ℂ) * g t‖ ^ 2) (Icc 0 L) :=
    ((hg'.sub ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.add hpc)).mul hgc)).norm).pow 2
  have cF : ContinuousOn F' (Icc 0 L) :=
    (hp'.mul cB).add (hpc.mul (continuousOn_const.mul (hgc.inner hg')))
  have hFTC := integral_eq_sub_of_hasDerivAt hF (hii cF)
  calc modeEnergy ν μ L g g'
      = ∫ t in (0 : ℝ)..L, (1 / 4 * ‖g' t - (ν : ℂ) * g t‖ ^ 2 + μ * ‖g t‖ ^ 2) := by
        unfold modeEnergy
        rw [integral_add ((hii cA).const_mul _) ((hii cB).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..L, (1 / 4 * F' t +
          1 / 4 * ‖g' t - ((ν + p t : ℝ) : ℂ) * g t‖ ^ 2) := by
        refine integral_congr fun t ht => ?_
        rw [hu] at ht
        simp only [hF', hode t ht]
        rw [calib_pointwise (g' t) (g t) ν (p t) μ κ hκ]
    _ = _ := by
        rw [integral_add ((hii cF).const_mul _) ((hii cC).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC]

/-! ### The Riccati calibrations -/

/-- `calibP κ ν C t = κ − ν − 2κ/(C e^{2κt} + 1)`. -/
def calibP (κ ν C t : ℝ) : ℝ := κ - ν - 2 * κ / (C * Real.exp (2 * κ * t) + 1)

/-- Its derivative. -/
def calibP' (κ C t : ℝ) : ℝ :=
  4 * κ ^ 2 * C * Real.exp (2 * κ * t) / (C * Real.exp (2 * κ * t) + 1) ^ 2

theorem calibP_den_pos {κ C : ℝ} (hC : 0 ≤ C) (t : ℝ) : 0 < C * Real.exp (2 * κ * t) + 1 := by
  have := Real.exp_pos (2 * κ * t); positivity

theorem hasDerivAt_calibP (κ ν : ℝ) {C : ℝ} (hC : 0 ≤ C) (t : ℝ) :
    HasDerivAt (calibP κ ν C) (calibP' κ C t) t := by
  have hD := calibP_den_pos (κ := κ) hC t
  have h1 : HasDerivAt (fun t => C * Real.exp (2 * κ * t) + 1)
      (C * (Real.exp (2 * κ * t) * (2 * κ))) t := by
    have := ((hasDerivAt_id t).const_mul (2 * κ)).exp
    simp only [id, mul_one] at this
    exact (this.const_mul C).add_const 1
  have h2 := (h1.inv hD.ne').const_mul (2 * κ)
  have h3 := h2.const_sub (κ - ν)
  unfold calibP calibP'
  convert h3 using 1
  field_simp
  ring

theorem continuous_calibP' (κ : ℝ) {C : ℝ} (hC : 0 ≤ C) : Continuous (calibP' κ C) := by
  unfold calibP'
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact pow_ne_zero 2 (calibP_den_pos hC t).ne'

theorem calibP_ode (κ ν : ℝ) {C : ℝ} (hC : 0 ≤ C) (t : ℝ) :
    calibP' κ C t = κ ^ 2 - (ν + calibP κ ν C t) ^ 2 := by
  have hD := (calibP_den_pos (κ := κ) hC t).ne'
  unfold calibP' calibP
  field_simp
  ring

/-! ### Lower bounds (one free end) -/

/-- `A = (κ + ν)/(κ − ν)`. -/
def calibA (κ ν : ℝ) : ℝ := (κ + ν) / (κ - ν)

/-- The free-left-end lower constant `κ − ν − 2κ/(A e^{2κL} + 1)`. -/
def lowR (κ ν L : ℝ) : ℝ := calibP κ ν (calibA κ ν) L

/-- The free-right-end lower constant `ν − κ + 2κ/(A e^{−2κL} + 1)`. -/
def lowL (κ ν L : ℝ) : ℝ := -calibP κ ν (calibA κ ν * Real.exp (-(2 * κ * L))) 0

theorem calibA_pos {κ ν : ℝ} (hν : |ν| < κ) : 0 < calibA κ ν := by
  have h1 : 0 < κ + ν := by linarith [neg_abs_le ν]
  have h2 : 0 < κ - ν := by linarith [le_abs_self ν]
  exact div_pos h1 h2

theorem calibP_calibA_zero {κ ν : ℝ} (hν : |ν| < κ) : calibP κ ν (calibA κ ν) 0 = 0 := by
  have h2 : 0 < κ - ν := by linarith [le_abs_self ν]
  have hk : 0 < κ := lt_of_le_of_lt (abs_nonneg ν) hν
  unfold calibP calibA
  rw [mul_zero, Real.exp_zero, mul_one]
  have : (κ + ν) / (κ - ν) + 1 = 2 * κ / (κ - ν) := by field_simp; ring
  rw [this]
  field_simp
  ring

theorem calibP_left_L {κ ν L : ℝ} (hν : |ν| < κ) :
    calibP κ ν (calibA κ ν * Real.exp (-(2 * κ * L))) L = 0 := by
  have e : calibA κ ν * Real.exp (-(2 * κ * L)) * Real.exp (2 * κ * L) = calibA κ ν := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h0 := calibP_calibA_zero hν
  unfold calibP at h0 ⊢
  rw [e]
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  exact h0

/-- **Lower bound, cut at the right end** (free left end). -/
theorem modeEnergy_ge_right {ν μ L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ)
    (hν : |ν| < κ) {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 L)) :
    1 / 4 * (lowR κ ν L * ‖g L‖ ^ 2) ≤ modeEnergy ν μ L g g' := by
  have hA := (calibA_pos hν).le
  rw [modeEnergy_eq_calib hL hκ hg hg' (fun t _ => hasDerivAt_calibP κ ν hA t)
    (continuous_calibP' κ hA).continuousOn (fun t _ => calibP_ode κ ν hA t),
    calibP_calibA_zero hν]
  have : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g' t - ((ν + calibP κ ν (calibA κ ν) t : ℝ) : ℂ) * g t‖ ^ 2 :=
    integral_nonneg hL fun _ _ => sq_nonneg _
  unfold lowR
  nlinarith

/-- **Lower bound, cut at the left end** (free right end). -/
theorem modeEnergy_ge_left {ν μ L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ)
    (hν : |ν| < κ) {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 L)) :
    1 / 4 * (lowL κ ν L * ‖g 0‖ ^ 2) ≤ modeEnergy ν μ L g g' := by
  have hA : 0 ≤ calibA κ ν * Real.exp (-(2 * κ * L)) :=
    mul_nonneg (calibA_pos hν).le (Real.exp_pos _).le
  rw [modeEnergy_eq_calib hL hκ hg hg' (fun t _ => hasDerivAt_calibP κ ν hA t)
    (continuous_calibP' κ hA).continuousOn (fun t _ => calibP_ode κ ν hA t),
    calibP_left_L hν]
  have : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g' t - ((ν + calibP κ ν (calibA κ ν *
      Real.exp (-(2 * κ * L))) t : ℝ) : ℂ) * g t‖ ^ 2 :=
    integral_nonneg hL fun _ _ => sq_nonneg _
  unfold lowL
  nlinarith

/-! ### Dirichlet test identities (constant calibrations) -/

theorem modeEnergy_eq_const_right {ν μ L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 L)) :
    modeEnergy ν μ L g g' = 1 / 4 * ((κ - ν) * (‖g L‖ ^ 2 - ‖g 0‖ ^ 2)) +
      1 / 4 * ∫ t in (0 : ℝ)..L, ‖g' t - (κ : ℂ) * g t‖ ^ 2 := by
  rw [modeEnergy_eq_calib hL hκ hg hg' (p := fun _ => κ - ν) (p' := fun _ => 0)
    (fun t _ => hasDerivAt_const t _) continuousOn_const (fun t _ => by ring)]
  congr 2
  · ring
  · refine integral_congr fun t _ => ?_
    simp only [add_sub_cancel]

theorem modeEnergy_eq_const_left {ν μ L κ : ℝ} (hL : 0 ≤ L) (hκ : κ ^ 2 = ν ^ 2 + 4 * μ)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc 0 L)) :
    modeEnergy ν μ L g g' = 1 / 4 * ((κ + ν) * (‖g 0‖ ^ 2 - ‖g L‖ ^ 2)) +
      1 / 4 * ∫ t in (0 : ℝ)..L, ‖g' t + (κ : ℂ) * g t‖ ^ 2 := by
  rw [modeEnergy_eq_calib hL hκ hg hg' (p := fun _ => -κ - ν) (p' := fun _ => 0)
    (fun t _ => hasDerivAt_const t _) continuousOn_const (fun t _ => by ring)]
  congr 2
  · ring
  · refine integral_congr fun t _ => ?_
    simp only [add_sub_cancel, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]

/-! ### Scalar bounds on the lower constants -/

theorem exp_neg_le_four {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 4
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial] ] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
  exact h

theorem calib_ratio_le {κ ν μ : ℝ} (hκ : κ ^ 2 = ν ^ 2 + 4 * μ) (hμ : 0 < μ) (hν : |ν| < κ) :
    (κ - ν) / (κ + ν) ≤ κ ^ 2 / μ ∧ (κ + ν) / (κ - ν) ≤ κ ^ 2 / μ := by
  have h1 : 0 < κ + ν := by linarith [neg_abs_le ν]
  have h2 : 0 < κ - ν := by linarith [le_abs_self ν]
  have hk : 0 < κ := by linarith
  have h4 : 4 * μ = (κ - ν) * (κ + ν) := by nlinarith
  have s1 : (κ - ν) ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith
  have s2 : (κ + ν) ^ 2 ≤ (2 * κ) ^ 2 := by nlinarith
  constructor
  · rw [div_le_div_iff₀ h1 hμ]; nlinarith [mul_le_mul_of_nonneg_right s1 h1.le]
  · rw [div_le_div_iff₀ h2 hμ]; nlinarith [mul_le_mul_of_nonneg_right s2 h2.le]

/-- `2κ X ≤ 3/(μ L⁴ κ)` for `X = A^{±1} e^{-2κL}`. -/
theorem two_kappa_mul_le {κ μ L X : ℝ} (hk : 0 < κ) (hμ : 0 < μ) (hL : 0 < L)
    (hX : X ≤ κ ^ 2 / μ * Real.exp (-(2 * κ * L))) :
    2 * κ * X ≤ 3 / (μ * L ^ 4 * κ) := by
  have he := exp_neg_le_four (x := 2 * κ * L) (by positivity)
  have h1 : 2 * κ * X ≤ 2 * κ * (κ ^ 2 / μ * (24 / (2 * κ * L) ^ 4)) := by
    gcongr
    exact hX.trans (mul_le_mul_of_nonneg_left he (by positivity))
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

theorem lowR_ge {κ ν μ L : ℝ} (hκ : κ ^ 2 = ν ^ 2 + 4 * μ) (hμ : 0 < μ) (hν : |ν| < κ)
    (hL : 0 < L) : κ - ν - 3 / (μ * L ^ 4 * κ) ≤ lowR κ ν L := by
  have hk : 0 < κ := lt_of_le_of_lt (abs_nonneg ν) hν
  have hA := calibA_pos hν
  have hE := Real.exp_pos (2 * κ * L)
  have hr := (calib_ratio_le hκ hμ hν).1
  set X := (calibA κ ν)⁻¹ * Real.exp (-(2 * κ * L)) with hXd
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ κ ^ 2 / μ * Real.exp (-(2 * κ * L)) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [calibA, inv_div]; exact hr
  have hb := two_kappa_mul_le hk hμ hL hX
  have hD : 2 * κ / (calibA κ ν * Real.exp (2 * κ * L) + 1) ≤ 2 * κ * X := by
    rw [hXd, Real.exp_neg, div_le_iff₀ (by positivity)]
    have : (calibA κ ν)⁻¹ * (Real.exp (2 * κ * L))⁻¹ * (calibA κ ν * Real.exp (2 * κ * L)) = 1 := by
      field_simp
    nlinarith [mul_pos hk (show 0 < (calibA κ ν)⁻¹ * (Real.exp (2 * κ * L))⁻¹ by positivity)]
  unfold lowR calibP
  linarith

theorem lowL_ge {κ ν μ L : ℝ} (hκ : κ ^ 2 = ν ^ 2 + 4 * μ) (hμ : 0 < μ) (hν : |ν| < κ)
    (hL : 0 < L) : κ + ν - 3 / (μ * L ^ 4 * κ) ≤ lowL κ ν L := by
  have hk : 0 < κ := lt_of_le_of_lt (abs_nonneg ν) hν
  have hA := calibA_pos hν
  have hr := (calib_ratio_le hκ hμ hν).2
  set X := calibA κ ν * Real.exp (-(2 * κ * L)) with hXd
  have hX0 : 0 ≤ X := by positivity
  have hX : X ≤ κ ^ 2 / μ * Real.exp (-(2 * κ * L)) :=
    mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
  have hb := two_kappa_mul_le hk hμ hL hX
  -- `2κ − 2κ/(X + 1) = 2κ X/(X + 1) ≤ 2κ X`
  have hD : 2 * κ - 2 * κ / (X * Real.exp (2 * κ * 0) + 1) ≤ 2 * κ * X := by
    rw [mul_zero, Real.exp_zero, mul_one]
    have hX1 : 0 < X + 1 := by linarith
    rw [show 2 * κ - 2 * κ / (X + 1) = 2 * κ * X / (X + 1) by field_simp; ring,
      div_le_iff₀ hX1]
    nlinarith [mul_nonneg (mul_nonneg hk.le hX0) hX0]
  unfold lowL calibP
  linarith

end ArithCoh.Jorgenson.Gluing.CollarDtN
