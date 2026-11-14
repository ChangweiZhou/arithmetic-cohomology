module

public import RequestProject.Jorgenson.Gluing.PairPolyakov

/-!
# A convex cap profile (gate cleanup, B6 cap convexity)

## The old profile is not convex

`capProfile δ = (|z|² + δ² β(|z|²/δ²))⁻¹` (`FlatNeckMetric.lean`), `β(t) = smoothTransition (2-t)`.
With `t = |z|²/δ²`, `D = δ²(t + β(t))`, the curvature has the sign of `-(t (log D)')'`
(`Δ_eucl f(|z|²) = 4(u f'' + f')`), i.e. `K ≥ 0` iff `h(t) = t(1 + β'(t))/(t + β(t))` is
nondecreasing. `h(1) = ½`, `h(2) = 1`, but `β'(3/2) = -smoothTransition'(1/2) = -2`, so
`h(3/2) = (3/2)(1-2)/(3/2+1/2) < 0`: the curvature of `capProfile` is **negative** somewhere on
the transition annulus `δ < |z| < √2 δ` (informal computation, not formalized). So the old
cutoff profile is not convex; we replace
it.

## The replacement `capProfile'`

In `t = |z|²/δ²` put `χ(t) = smoothTransition (t - 1)` (`0` on `t ≤ 1`, `1` on `t ≥ 2`,
nondecreasing) and
`g(t) = C - log(t+1) - ∫₀ᵗ χ(s)/(s(s+1)) ds`, `C = ∫₀² χ/(s(s+1)) + log(3/2)`,
`capProfile' δ z = e^{g(|z|²/δ²)}/δ²`. Then `g' = -(1-χ)/(t+1) - χ/t` interpolates the cap and
cylinder log-derivatives, and the key identity (`capLog_radial_identity`) is

  `t g'' + g' = -(1 - χ)/(t+1)² - χ'/(t+1) ≤ 0`,

so `Δ_eucl log capProfile' ≤ 0`, i.e. curvature `K = -Δ log ρ/(2ρ) ≥ 0` **everywhere**
(`capProfile'_laplacian_log_nonpos`, `capProfile'_curvature_nonneg`), strictly `> 0` on
`|z|² < 2δ²` (`capProfile'_laplacian_log_neg`). In `s = log|z|` this is the warped-product form
`e^{2φ(s)}(ds² + dθ²)` with `φ` concave. The profile is exactly the round cap
`e^C (|z|² + δ²)⁻¹` on `|z| ≤ δ` (`capProfile'_cap`) and exactly the flat cylinder `|z|⁻²` on
`|z|² ≥ 2δ²` (`capProfile'_cylinder`).

`cappedDensity' a δ = outerCut·a + (1 - outerCut)·capProfile' δ` has the same matching
properties as `cappedDensity`: `cappedDensity'_outer`, `cappedDensity'_cylinder`,
`cappedDensity'_cap` (round cap up to the constant `e^C`), and curvature `≥ 0` on the whole
capped region `|z| < ¼` (`cappedDensity'_laplacian_log_nonpos`).

## The cap Robin coefficient

`capRobin_nonneg_of_potential`: if a cap mode satisfies `u'' = V u` with `V ≥ 0` on `[T, ∞)`
(tip at `∞`) and `u u' → 0` at the tip, then `b = -u'(T)/u(T) ≥ 0` and `u' T = -b u T` (the
convention of `capDtN`). Proof: `(u u')' = u'² + V u² ≥ 0`.

**Not done here:** separating variables for the spin operator on the cap, i.e. showing that
the NS mode `ν` of `(S + μ)u = 0` on `(capProfile', spin frame)` is, after the conjugation
`u = e^{φ/2} v` removing the first-order term, an ODE `v'' = V_ν v` with `V_ν ≥ 0` from `K ≥ 0`
(`V_ν = ν² + 4μ e^{2φ} - νφ' + φ''/2 - φ'²/4` type terms; the sign of the `νφ'` and `φ''` terms is
exactly where Lichnerowicz/`K ≥ 0` must enter), together with the tip behaviour. So `b_ν ≥ 0`
for the actual cap remains an input to `abs_capDtN_sub_le` / `nsCap_sum_le`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean

/-! ### The Laplacian of a radial function `H (‖w‖²)` -/

theorem hasFDerivAt_radial {H H' : ℝ → ℝ} {w : ℂ} (h : HasDerivAt H (H' (‖w‖ ^ 2)) (‖w‖ ^ 2)) :
    HasFDerivAt (fun v : ℂ => H (‖v‖ ^ 2)) (H' (‖w‖ ^ 2) • (2 • innerSL ℝ w)) w :=
  h.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt

/-- **Radial Laplacian.** `Δ_eucl H(|z|²) = 4 (|z|² H''(|z|²) + H'(|z|²))`. -/
theorem chartHeatMetricJetLaplacian_radial {H H' : ℝ → ℝ} {H'' : ℝ} {z : ℂ}
    (h1 : ∀ᶠ u in 𝓝 (‖z‖ ^ 2), HasDerivAt H (H' u) u)
    (h2 : HasDerivAt H' H'' (‖z‖ ^ 2)) :
    chartHeatMetricJetLaplacian (fun w => H (‖w‖ ^ 2)) z =
      4 * (‖z‖ ^ 2 * H'' + H' (‖z‖ ^ 2)) := by
  have hN : Tendsto (fun w : ℂ => ‖w‖ ^ 2) (𝓝 z) (𝓝 (‖z‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto z)
  have hev : fderiv ℝ (fun v : ℂ => H (‖v‖ ^ 2)) =ᶠ[𝓝 z]
      fun w => H' (‖w‖ ^ 2) • (2 • innerSL ℝ w) := by
    filter_upwards [hN.eventually h1] with w hw
    exact (hasFDerivAt_radial hw).fderiv
  have hc : HasFDerivAt (fun w : ℂ => H' (‖w‖ ^ 2)) (H'' • (2 • innerSL ℝ z)) z :=
    h2.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hL : HasFDerivAt (fun w : ℂ => (2 • innerSL ℝ w : ℂ →L[ℝ] ℝ))
      (2 • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) z := by
    simpa using ((2 • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ))).hasFDerivAt (x := z)
  have hD : HasFDerivAt (fun w : ℂ => H' (‖w‖ ^ 2) • (2 • innerSL ℝ w : ℂ →L[ℝ] ℝ)) _ z :=
    hc.smul hL
  unfold chartHeatMetricJetLaplacian
  rw [hev.fderiv_eq, hD.fderiv]
  simp [Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  ring
/-! ### The one-variable profile (normalized variable `t = |z|²/δ²`) -/

/-- The gluing cutoff `χ(t)`: `0` for `t ≤ 1`, `1` for `t ≥ 2`, nondecreasing. -/
def capCut (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem capCut_zero {t : ℝ} (ht : t ≤ 1) : capCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem capCut_one {t : ℝ} (ht : 2 ≤ t) : capCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem capCut_nonneg (t : ℝ) : 0 ≤ capCut t := Real.smoothTransition.nonneg _

theorem capCut_le_one (t : ℝ) : capCut t ≤ 1 := Real.smoothTransition.le_one _

theorem capCut_lt_one {t : ℝ} (ht : t < 2) : capCut t < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem capCut_contDiff : ContDiff ℝ ∞ capCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem capCut_monotone : Monotone capCut :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem capCut_hasDerivAt (t : ℝ) : HasDerivAt capCut (deriv capCut t) t :=
  ((capCut_contDiff.differentiable (by simp)) t).hasDerivAt

theorem deriv_capCut_nonneg (t : ℝ) : 0 ≤ deriv capCut t := capCut_monotone.deriv_nonneg

theorem capCut_eventually_zero {t : ℝ} (ht : t < 1) : capCut =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds ht] with s hs using capCut_zero (le_of_lt hs)

theorem deriv_capCut_zero {t : ℝ} (ht : t < 1) : deriv capCut t = 0 := by
  rw [(capCut_eventually_zero ht).deriv_eq]; simp

/-- The integrand `χ(t)/(t(t+1))` (`= χ (1/t - 1/(t+1))`), zero for `t ≤ 1`. -/
def capIntegrand (t : ℝ) : ℝ := capCut t / (t * (t + 1))

theorem capIntegrand_zero {t : ℝ} (ht : t ≤ 1) : capIntegrand t = 0 := by
  simp [capIntegrand, capCut_zero ht]

/-- The derivative of `capIntegrand`. -/
def capIntegrandDeriv (t : ℝ) : ℝ :=
  (deriv capCut t * (t * (t + 1)) - capCut t * (2 * t + 1)) / (t * (t + 1)) ^ 2

theorem capIntegrand_hasDerivAt (t : ℝ) : HasDerivAt capIntegrand (capIntegrandDeriv t) t := by
  rcases lt_or_ge t 1 with ht | ht
  · have hz : capIntegrandDeriv t = 0 := by
      simp [capIntegrandDeriv, capCut_zero ht.le, deriv_capCut_zero ht]
    rw [hz]
    have hev : capIntegrand =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using capIntegrand_zero (le_of_lt hs)
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hd : t * (t + 1) ≠ 0 := by positivity
    have hq : HasDerivAt (fun s : ℝ => s * (s + 1)) (1 * (t + 1) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).add_const 1)
    have := (capCut_hasDerivAt t).div hq hd
    unfold capIntegrandDeriv
    convert this using 2
    ring

theorem capIntegrand_contDiff : ContDiff ℝ ∞ capIntegrand := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t 1 with ht | ht
  · have hev : capIntegrand =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using capIntegrand_zero (le_of_lt hs)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hd : t * (t + 1) ≠ 0 := by positivity
    exact capCut_contDiff.contDiffAt.div (contDiffAt_id.mul (contDiffAt_id.add contDiffAt_const)) hd

theorem capIntegrand_continuous : Continuous capIntegrand :=
  capIntegrand_contDiff.continuous

/-- `I(t) = ∫₀ᵗ χ(s)/(s(s+1)) ds`. -/
def capIntegral (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, capIntegrand s

theorem capIntegral_hasDerivAt (t : ℝ) : HasDerivAt capIntegral (capIntegrand t) t :=
  (capIntegrand_continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem capIntegral_contDiff : ContDiff ℝ ∞ capIntegral := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (capIntegral_hasDerivAt t).differentiableAt, ?_⟩
  have : deriv capIntegral = capIntegrand := funext fun t => (capIntegral_hasDerivAt t).deriv
  rw [this]; exact capIntegrand_contDiff

theorem capIntegral_zero {t : ℝ} (ht : t ≤ 1) : capIntegral t = 0 := by
  unfold capIntegral
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
  · simp
  · apply capIntegrand_zero
    rcases mem_uIcc.mp hs with h | h <;> linarith [h.1, h.2]

theorem capIntegral_cyl {t : ℝ} (ht : 2 ≤ t) :
    capIntegral t = capIntegral 2 + (Real.log t - Real.log (t + 1)) -
      (Real.log 2 - Real.log 3) := by
  unfold capIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (capIntegrand_continuous.intervalIntegrable 0 2)
    (capIntegrand_continuous.intervalIntegrable 2 t)]
  have hderiv : ∀ s ∈ uIcc (2 : ℝ) t,
      HasDerivAt (fun s => Real.log s - Real.log (s + 1)) (capIntegrand s) s := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 := (Real.hasDerivAt_log hs0.ne').sub
      ((Real.hasDerivAt_log (by linarith : s + 1 ≠ 0)).comp s ((hasDerivAt_id s).add_const 1))
    convert h1 using 1
    simp only [capIntegrand, capCut_one hs.1]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (capIntegrand_continuous.intervalIntegrable 2 t)]
  norm_num
  ring

/-- The normalizing constant `C = I(2) + log(3/2)` making the cylinder exactly `|z|⁻²`. -/
def capConst : ℝ := capIntegral 2 + Real.log (3 / 2)

/-- `log` of the normalized profile: `g(t) = C - log(t+1) - I(t)`. -/
def capLog (t : ℝ) : ℝ := capConst - Real.log (t + 1) - capIntegral t

theorem capLog_cap {t : ℝ} (ht : t ≤ 1) : capLog t = capConst - Real.log (t + 1) := by
  simp [capLog, capIntegral_zero ht]

theorem capLog_cyl {t : ℝ} (ht : 2 ≤ t) : capLog t = -Real.log t := by
  rw [capLog, capIntegral_cyl ht, capConst,
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- `g'(t) = -1/(t+1) - χ(t)/(t(t+1))`. -/
def capLogD (t : ℝ) : ℝ := -(1 / (t + 1)) - capIntegrand t

/-- `g''(t) = 1/(t+1)² - (χ/(t(t+1)))'`. -/
def capLogDD (t : ℝ) : ℝ := 1 / (t + 1) ^ 2 - capIntegrandDeriv t

theorem capLog_hasDerivAt {t : ℝ} (ht : -1 < t) : HasDerivAt capLog (capLogD t) t := by
  have h1 : t + 1 ≠ 0 := by linarith
  have hl := (Real.hasDerivAt_log h1).comp t ((hasDerivAt_id t).add_const 1)
  have := ((hasDerivAt_const t capConst).sub hl).sub (capIntegral_hasDerivAt t)
  unfold capLogD
  convert this using 1
  simp

theorem capLogD_hasDerivAt {t : ℝ} (ht : -1 < t) : HasDerivAt capLogD (capLogDD t) t := by
  have h1 : t + 1 ≠ 0 := by linarith
  have hi : HasDerivAt (fun s : ℝ => 1 / (s + 1)) (-(1 * 1) / (t + 1) ^ 2) t := by
    have := ((hasDerivAt_id t).add_const 1).inv h1
    simpa [one_div] using this
  have := (hi.neg).sub (capIntegrand_hasDerivAt t)
  unfold capLogDD
  convert this using 1
  ring

theorem capLog_contDiffAt {t : ℝ} (ht : -1 < t) : ContDiffAt ℝ ∞ capLog t := by
  have h1 : t + 1 ≠ 0 := by linarith
  have hl : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (s + 1)) t :=
    (Real.contDiffAt_log.mpr h1).comp t (contDiffAt_id.add contDiffAt_const)
  exact (contDiffAt_const.sub hl).sub capIntegral_contDiff.contDiffAt

/-- **The concavity identity.** For `t ≥ 0`:
`t g''(t) + g'(t) = -(1 - χ(t))/(t+1)² - χ'(t)/(t+1)` (both terms `≤ 0`). -/
theorem capLog_radial_identity {t : ℝ} (ht : 0 ≤ t) :
    t * capLogDD t + capLogD t = -(1 - capCut t) / (t + 1) ^ 2 - deriv capCut t / (t + 1) := by
  rcases lt_or_ge t 1 with h1 | h1
  · have hc := capCut_zero h1.le
    have hd := deriv_capCut_zero h1
    simp only [capLogDD, capLogD, capIntegrandDeriv, capIntegrand, hc, hd]
    have : t + 1 ≠ 0 := by linarith
    field_simp
    ring
  · have ht0 : 0 < t := by linarith
    have : t + 1 ≠ 0 := by linarith
    simp only [capLogDD, capLogD, capIntegrandDeriv, capIntegrand]
    field_simp
    ring

theorem capLog_radial_nonpos {t : ℝ} (ht : 0 ≤ t) : t * capLogDD t + capLogD t ≤ 0 := by
  rw [capLog_radial_identity ht]
  have h1 : 0 < t + 1 := by linarith
  have := capCut_le_one t
  have := deriv_capCut_nonneg t
  have hA : 0 ≤ (1 - capCut t) / (t + 1) ^ 2 := by apply div_nonneg <;> nlinarith
  have hB : 0 ≤ deriv capCut t / (t + 1) := div_nonneg (by assumption) h1.le
  rw [neg_div]; linarith

theorem capLog_radial_neg {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 2) :
    t * capLogDD t + capLogD t < 0 := by
  rw [capLog_radial_identity ht]
  have h1 : 0 < t + 1 := by linarith
  have := capCut_lt_one ht2
  have := deriv_capCut_nonneg t
  have hA : 0 < (1 - capCut t) / (t + 1) ^ 2 := by apply div_pos <;> nlinarith
  have hB : 0 ≤ deriv capCut t / (t + 1) := div_nonneg (by assumption) h1.le
  rw [neg_div]; linarith

/-! ### The convex cap profile -/

/-- **The convex cap profile** `capProfile' δ z = e^{g(|z|²/δ²)}/δ²`: exactly the round cap
`e^C (|z|² + δ²)⁻¹` for `|z| ≤ δ`, exactly the flat cylinder `|z|⁻²` for `|z|² ≥ 2δ²`, with
curvature `≥ 0` everywhere (`capProfile'_laplacian_log_nonpos`). In the variable `s = log|z|`,
`capProfile' |dz|² = e^{2φ(s)} (ds² + dθ²)` with `φ` concave (warped-product form). -/
def capProfile' (δ : ℝ) (z : ℂ) : ℝ := Real.exp (capLog (‖z‖ ^ 2 / δ ^ 2)) / δ ^ 2

theorem capProfile'_pos {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 < capProfile' δ z :=
  div_pos (Real.exp_pos _) (pow_pos hδ 2)

theorem capProfile'_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (capProfile' δ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have ht : -1 < ‖z‖ ^ 2 / δ ^ 2 := by
    have : 0 ≤ ‖z‖ ^ 2 / δ ^ 2 := by positivity
    linarith
  have hin : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2 / δ ^ 2) z :=
    ((contDiff_norm_sq ℝ).div_const _).contDiffAt
  exact ((Real.contDiff_exp.contDiffAt).comp z ((capLog_contDiffAt ht).comp z hin)).div_const _

/-- **The round cap** on `|z| ≤ δ`. -/
theorem capProfile'_cap {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ ≤ δ) :
    capProfile' δ z = Real.exp capConst / (‖z‖ ^ 2 + δ ^ 2) := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hz2 : ‖z‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have ht : ‖z‖ ^ 2 / δ ^ 2 ≤ 1 := (div_le_one hδ2).mpr hz2
  have h1 : 0 < ‖z‖ ^ 2 / δ ^ 2 + 1 := by positivity
  rw [capProfile', capLog_cap ht, Real.exp_sub, Real.exp_log h1]
  field_simp

/-- **The flat cylinder** on `|z|² ≥ 2δ²`. -/
theorem capProfile'_cylinder {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 2 * δ ^ 2 ≤ ‖z‖ ^ 2) :
    capProfile' δ z = (‖z‖ ^ 2)⁻¹ := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have ht : 2 ≤ ‖z‖ ^ 2 / δ ^ 2 := (le_div_iff₀ hδ2).mpr hz
  have h0 : 0 < ‖z‖ ^ 2 / δ ^ 2 := by linarith
  rw [capProfile', capLog_cyl ht, Real.exp_neg, Real.exp_log h0]
  have : 0 < ‖z‖ ^ 2 := by nlinarith
  field_simp

/-- **Laplacian of `log capProfile'`**:
`Δ_eucl log ρ = (4/δ²)·(-(1 - χ(t))/(t+1)² - χ'(t)/(t+1))`, `t = |z|²/δ²`. -/
theorem capProfile'_laplacian_log {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    chartHeatMetricJetLaplacian (fun w => Real.log (capProfile' δ w)) z =
      4 / δ ^ 2 * (‖z‖ ^ 2 / δ ^ 2 * capLogDD (‖z‖ ^ 2 / δ ^ 2) +
        capLogD (‖z‖ ^ 2 / δ ^ 2)) := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  have hfun : (fun w => Real.log (capProfile' δ w)) =
      fun w => (fun u => capLog (u / δ ^ 2) - Real.log (δ ^ 2)) (‖w‖ ^ 2) := by
    funext w
    rw [capProfile', Real.log_div (Real.exp_pos _).ne' hδ2.ne', Real.log_exp]
  rw [hfun]
  have h1 : ∀ᶠ u in 𝓝 (‖z‖ ^ 2), HasDerivAt (fun u => capLog (u / δ ^ 2) - Real.log (δ ^ 2))
      ((fun u => capLogD (u / δ ^ 2) * (1 / δ ^ 2)) u) u := by
    have hopen : Ioi (-δ ^ 2) ∈ 𝓝 (‖z‖ ^ 2) :=
      Ioi_mem_nhds (by have := sq_nonneg ‖z‖; linarith)
    filter_upwards [hopen] with u hu
    have hu' : -1 < u / δ ^ 2 := by
      rw [lt_div_iff₀ hδ2]; simpa using hu
    have := (capLog_hasDerivAt hu').comp u ((hasDerivAt_id u).div_const (δ ^ 2))
    simpa using this.sub_const (Real.log (δ ^ 2))
  have hz' : -1 < ‖z‖ ^ 2 / δ ^ 2 := by
    have : 0 ≤ ‖z‖ ^ 2 / δ ^ 2 := by positivity
    linarith
  have h2 : HasDerivAt (fun u => capLogD (u / δ ^ 2) * (1 / δ ^ 2))
      (capLogDD (‖z‖ ^ 2 / δ ^ 2) * (1 / δ ^ 2) * (1 / δ ^ 2)) (‖z‖ ^ 2) := by
    have := ((capLogD_hasDerivAt hz').comp (‖z‖ ^ 2)
      ((hasDerivAt_id _).div_const (δ ^ 2))).mul_const (1 / δ ^ 2)
    simp only [Function.comp_def, id] at this
    exact this
  rw [chartHeatMetricJetLaplacian_radial h1 h2]
  field_simp

/-- **Curvature `≥ 0` everywhere**: `Δ_eucl log capProfile' ≤ 0`. -/
theorem capProfile'_laplacian_log_nonpos {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    chartHeatMetricJetLaplacian (fun w => Real.log (capProfile' δ w)) z ≤ 0 := by
  rw [capProfile'_laplacian_log hδ]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (capLog_radial_nonpos (by positivity))

/-- **Curvature `> 0` on the whole cap `|z|² < 2δ²`** (round part and transition). -/
theorem capProfile'_laplacian_log_neg {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ ^ 2 < 2 * δ ^ 2) :
    chartHeatMetricJetLaplacian (fun w => Real.log (capProfile' δ w)) z < 0 := by
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  rw [capProfile'_laplacian_log hδ]
  exact mul_neg_of_pos_of_neg (by positivity)
    (capLog_radial_neg (by positivity) ((div_lt_iff₀ hδ2).mpr hz))

/-- The Gaussian curvature `K = -Δ_eucl log ρ / (2ρ)` of `capProfile' δ` is `≥ 0`. -/
theorem capProfile'_curvature_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    0 ≤ -chartHeatMetricJetLaplacian (fun w => Real.log (capProfile' δ w)) z /
      (2 * capProfile' δ z) :=
  div_nonneg (neg_nonneg.mpr (capProfile'_laplacian_log_nonpos hδ z))
    (by have := capProfile'_pos hδ z; linarith)

/-! ### The convex capped density on a marked disk -/

/-- **The convex capped density**: background `a` for `|z| ≥ ½`, `capProfile' δ` for `|z| ≤ ¼`. -/
def cappedDensity' (a : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ :=
  outerCut z * a z + (1 - outerCut z) * capProfile' δ z

theorem cappedDensity'_pos (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (ha : 0 < a z) :
    0 < cappedDensity' a δ z := by
  have h := Degeneration.Plumbing.convex_pair_pos (outerCut_mem z).1 (outerCut_mem z).2 (capProfile'_pos hδ z) ha
  unfold cappedDensity'
  linarith

theorem cappedDensity'_outer (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    cappedDensity' a δ z = a z := by
  simp [cappedDensity', outerCut_one hz]

theorem cappedDensity'_inner (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : ‖z‖ ^ 2 ≤ 1 / 16) :
    cappedDensity' a δ z = capProfile' δ z := by
  simp [cappedDensity', outerCut_zero hz]

/-- **The flat cylinder** `|dz|²/|z|²` on `2δ² ≤ |z|² ≤ 1/16` (as `cappedDensity_cylinder`). -/
theorem cappedDensity'_cylinder (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (h1 : 2 * δ ^ 2 ≤ ‖z‖ ^ 2) (h2 : ‖z‖ ^ 2 ≤ 1 / 16) :
    cappedDensity' a δ z = (‖z‖ ^ 2)⁻¹ := by
  rw [cappedDensity'_inner a δ h2, capProfile'_cylinder hδ h1]

/-- **The round cap** `e^C (|z|² + δ²)⁻¹` on `|z| ≤ δ ≤ ¼` (as `cappedDensity_cap`, up to the
constant `e^C`, `C = capConst`). -/
theorem cappedDensity'_cap (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) {z : ℂ}
    (hz : ‖z‖ ≤ δ) : cappedDensity' a δ z = Real.exp capConst / (‖z‖ ^ 2 + δ ^ 2) := by
  have hz4 : ‖z‖ ≤ 1 / 4 := hz.trans hδ'
  have : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg z]
  rw [cappedDensity'_inner a δ this, capProfile'_cap hδ hz]

theorem cappedDensity'_eventuallyEq {a : ℂ → ℝ} {δ : ℝ} {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    (fun w => Real.log (cappedDensity' a δ w)) =ᶠ[𝓝 z]
      fun w => Real.log (capProfile' δ w) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) (1 / 4) by
    simpa using hz)] with w hw
  have hw' : ‖w‖ < 1 / 4 := by simpa using hw
  have : ‖w‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg w]
  rw [cappedDensity'_inner a δ this]

/-- **Cap convexity**: curvature `≥ 0` on the whole capped region `|z| < ¼` (round cap,
transition annulus `δ ≤ |z| ≤ √2δ`, and flat cylinder). -/
theorem cappedDensity'_laplacian_log_nonpos (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z‖ < 1 / 4) :
    chartHeatMetricJetLaplacian (fun w => Real.log (cappedDensity' a δ w)) z ≤ 0 := by
  rw [chartHeatMetricJetLaplacian_congr (cappedDensity'_eventuallyEq hz)]
  exact capProfile'_laplacian_log_nonpos hδ z

theorem cappedDensity'_curvature_nonneg (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : ‖z‖ < 1 / 4) (ha : 0 < a z) :
    0 ≤ -chartHeatMetricJetLaplacian (fun w => Real.log (cappedDensity' a δ w)) z /
      (2 * cappedDensity' a δ z) :=
  div_nonneg (neg_nonneg.mpr (cappedDensity'_laplacian_log_nonpos a hδ hz))
    (by have := cappedDensity'_pos a hδ ha; linarith)

/-- Strict positivity of the curvature on `|z|² < 2δ²`, `2δ² ≤ 1/16`. -/
theorem cappedDensity'_laplacian_log_neg (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : 2 * δ ^ 2 ≤ 1 / 16)
    {z : ℂ} (hz : ‖z‖ ^ 2 < 2 * δ ^ 2) :
    chartHeatMetricJetLaplacian (fun w => Real.log (cappedDensity' a δ w)) z < 0 := by
  have hz' : ‖z‖ < 1 / 4 := by
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg z]
  rw [chartHeatMetricJetLaplacian_congr (cappedDensity'_eventuallyEq hz')]
  exact capProfile'_laplacian_log_neg hδ hz

/-! ### The cap Robin coefficient: `b ≥ 0` from a nonnegative mode potential -/

/-- **Robin sign from a nonnegative potential (finite tip).** If `u'' = V u` on `[T, T₁]` with
`V ≥ 0` and `u u' ≤ 0` at `T₁`, then `u u' ≤ 0` at `T`: `(u u')' = u'² + V u² ≥ 0`. -/
theorem robin_mul_nonpos_of_potential {T T₁ : ℝ} (hT : T ≤ T₁) {u u' V : ℝ → ℝ}
    (hu : ∀ t ∈ Icc T T₁, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc T T₁, HasDerivAt u' (V t * u t) t) (hV : ∀ t ∈ Icc T T₁, 0 ≤ V t)
    (htip : u T₁ * u' T₁ ≤ 0) : u T * u' T ≤ 0 := by
  have hd : ∀ t ∈ Icc T T₁, HasDerivAt (fun s => u s * u' s)
      (u' t * u' t + u t * (V t * u t)) t := fun t ht => (hu t ht).mul (hu' t ht)
  have hmono : MonotoneOn (fun s => u s * u' s) (Icc T T₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc T T₁)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      have := hV t (interior_subset ht)
      nlinarith [mul_self_nonneg (u' t), mul_nonneg this (mul_self_nonneg (u t))]
  have := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only at this
  linarith

/-- **Robin sign from a nonnegative potential (tip at infinity).** If `u'' = V u` on `[T, ∞)`
with `V ≥ 0` and `u u' → 0` at the tip, then `u u' ≤ 0` at `T`. -/
theorem robin_mul_nonpos_of_potential_atTop {T : ℝ} {u u' V : ℝ → ℝ}
    (hu : ∀ t ∈ Ici T, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Ici T, HasDerivAt u' (V t * u t) t) (hV : ∀ t ∈ Ici T, 0 ≤ V t)
    (htip : Tendsto (fun t => u t * u' t) atTop (𝓝 0)) : u T * u' T ≤ 0 := by
  have hd : ∀ t ∈ Ici T, HasDerivAt (fun s => u s * u' s)
      (u' t * u' t + u t * (V t * u t)) t := fun t ht => (hu t ht).mul (hu' t ht)
  have hmono : MonotoneOn (fun s => u s * u' s) (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      have := hV t (interior_subset ht)
      nlinarith [mul_self_nonneg (u' t), mul_self_nonneg (u t), mul_nonneg this (mul_self_nonneg (u t))]
  have hev : ∀ᶠ t in atTop, u T * u' T ≤ u t * u' t := by
    filter_upwards [eventually_ge_atTop T] with t ht using
      hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  exact ge_of_tendsto htip hev

/-- **The cap coefficient `b = -u'(T)/u(T)` is `≥ 0`** (in the convention of `capDtN`:
`u' T = -b u T`, `t` increasing into the cap), whenever the mode satisfies `u'' = V u` with
`V ≥ 0` on the cap and `u u' → 0` at the tip. -/
theorem capRobin_nonneg_of_potential {T : ℝ} {u u' V : ℝ → ℝ}
    (hu : ∀ t ∈ Ici T, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Ici T, HasDerivAt u' (V t * u t) t) (hV : ∀ t ∈ Ici T, 0 ≤ V t)
    (htip : Tendsto (fun t => u t * u' t) atTop (𝓝 0)) (hT : u T ≠ 0) :
    0 ≤ -u' T / u T ∧ u' T = -(-u' T / u T) * u T := by
  have h := robin_mul_nonpos_of_potential_atTop hu hu' hV htip
  refine ⟨?_, by field_simp⟩
  have hsq : 0 < u T ^ 2 := by positivity
  rw [show -u' T / u T = -(u T * u' T) / u T ^ 2 by field_simp]
  exact div_nonneg (by linarith) hsq.le

end ArithCoh.Jorgenson.Gluing
