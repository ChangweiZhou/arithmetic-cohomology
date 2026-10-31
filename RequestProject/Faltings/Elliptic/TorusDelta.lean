module

public import RequestProject.Faltings.Elliptic.TorusGreen

/-!
# `‖dz‖` and `δ` at genus one, torus form (rows E07, E04, E05; milestone M20b)

Faltings, pp. 417–419. With `g_τ = faltingsEllipticTorusGreen τ`, `τ = a + ib`:

* E07 (the half-period identity, p. 418):
  `g(1/2) + g(τ/2) + g((1+τ)/2) = log 2` (`faltingsEllipticTorusGreen_halfPeriods`);
* E04 (torus form): `log‖dz‖ := lim_{z → 0}(log|z| - g_τ(z))` (`faltingsEllipticDzNorm`), and
  `‖dz/√b‖ = (2π)⁻¹ ‖η‖(τ)⁻²` (`faltingsEllipticDzNorm_div_sqrt`);
* E05 (torus form): `δ := 8(c + log‖dz/√b‖)` with `c = -log‖η‖` (`faltingsEllipticTorusDelta`)
  equals `-log‖Δ‖(τ) - 8 log(2π)` (`faltingsEllipticTorusDelta_eq`), and the p. 417 identity
  `‖θ‖(τ, z + (1+τ)/2) = exp(-δ/8) · ‖dz/√b‖ · G(0, z)` holds with `G = exp g_τ`
  (`faltingsEllipticThetaNorm_eq_delta`).

That `c = -log‖η‖` is the normalizing constant of the Green function (`∫ g_τ dμ = 0`) is
`TorusGreenNormalization.lean`. The identifications with `residueMetric` and with d5's
`faltingsDelta` on an elliptic `X_w` are M20d (decision 11).
-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Real

namespace ArithCoh.Faltings.Elliptic

/-! ### E07: the three half periods -/

/-- `‖θ‖(τ,0) ‖θ‖(τ,1/2) ‖θ‖(τ,τ/2) = 2 ‖η‖(τ)³` (from E06 (a)). -/
theorem faltingsEllipticThetaNorm_halfPeriods_prod {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticThetaNorm τ 0 * faltingsEllipticThetaNorm τ (1 / 2) *
        faltingsEllipticThetaNorm τ (τ / 2) = 2 * faltingsEllipticEtaNorm τ ^ 3 := by
  have h := congrArg norm (faltingsElliptic_jacobi_thetaNull hτ)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, norm_mul, norm_pow] at h
  have hre : (π * I * τ / 4).re = -(π * τ.im / 4) := by simp [Complex.mul_re]; ring
  rw [hre] at h
  simp only [Complex.norm_ofNat] at h
  unfold faltingsEllipticThetaNorm faltingsEllipticEtaNorm
  have him : (τ / 2).im = τ.im / 2 := by simp
  rw [him, show ((1 : ℂ) / 2).im = 0 by simp, Complex.zero_im]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, mul_one]
  have he : Real.exp (-π * (τ.im / 2) ^ 2 / τ.im) = Real.exp (-(π * τ.im / 4)) := by
    congr 1; field_simp; ring
  rw [he]
  have hθ : ‖jacobiTheta₂ 0 τ‖ * ‖jacobiTheta₂ (1 / 2) τ‖ * ‖jacobiTheta₂ (τ / 2) τ‖ =
      2 * ‖ModularForm.eta τ‖ ^ 3 / Real.exp (-(π * τ.im / 4)) := by
    rw [eq_div_iff (Real.exp_pos _).ne', ← h]; ring
  calc τ.im ^ (1 / 4 : ℝ) * ‖jacobiTheta₂ 0 τ‖ * (τ.im ^ (1 / 4 : ℝ) * ‖jacobiTheta₂ (1 / 2) τ‖) *
        (τ.im ^ (1 / 4 : ℝ) * Real.exp (-(π * τ.im / 4)) * ‖jacobiTheta₂ (τ / 2) τ‖)
      = (τ.im ^ (1 / 4 : ℝ)) ^ 3 * Real.exp (-(π * τ.im / 4)) *
          (‖jacobiTheta₂ 0 τ‖ * ‖jacobiTheta₂ (1 / 2) τ‖ * ‖jacobiTheta₂ (τ / 2) τ‖) := by ring
    _ = _ := by rw [hθ]; field_simp

/-- **The half-period identity** (p. 418): `g(1/2) + g(τ/2) + g((1+τ)/2) = log 2`. -/
theorem faltingsEllipticTorusGreen_halfPeriods {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticTorusGreen τ (1 / 2) + faltingsEllipticTorusGreen τ (τ / 2) +
      faltingsEllipticTorusGreen τ ((1 + τ) / 2) = Real.log 2 := by
  unfold faltingsEllipticTorusGreen
  rw [show (1 / 2 : ℂ) + (1 + τ) / 2 = τ / 2 + 1 by ring,
    show τ / 2 + (1 + τ) / 2 = 1 / 2 + τ by ring,
    show (1 + τ) / 2 + (1 + τ) / 2 = 0 + 1 + τ by ring,
    faltingsEllipticThetaNorm_add_one, faltingsEllipticThetaNorm_add_tau hτ,
    faltingsEllipticThetaNorm_add_tau hτ, faltingsEllipticThetaNorm_add_one]
  have hP := faltingsEllipticThetaNorm_halfPeriods_prod hτ
  have hη := faltingsEllipticEtaNorm_pos hτ
  have hprod_pos : 0 < faltingsEllipticThetaNorm τ 0 * faltingsEllipticThetaNorm τ (1 / 2) *
      faltingsEllipticThetaNorm τ (τ / 2) := by rw [hP]; positivity
  have h0 : faltingsEllipticThetaNorm τ 0 ≠ 0 := by
    intro h; rw [h] at hprod_pos; simp at hprod_pos
  have h1 : faltingsEllipticThetaNorm τ (1 / 2) ≠ 0 := by
    intro h; rw [h] at hprod_pos; simp at hprod_pos
  have h2 : faltingsEllipticThetaNorm τ (τ / 2) ≠ 0 := by
    intro h; rw [h] at hprod_pos; simp at hprod_pos
  have hlog := congrArg Real.log hP
  rw [Real.log_mul (mul_ne_zero h0 h1) h2, Real.log_mul h0 h1,
    Real.log_mul two_ne_zero (pow_ne_zero _ hη.ne'), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-! ### E04: `‖dz‖` -/

/-- `log|z| - g_τ(z) → log(√b / (2π‖η‖²))`. -/
theorem faltingsElliptic_log_sub_green_tendsto {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun z : ℂ => Real.log ‖z‖ - faltingsEllipticTorusGreen τ z) (𝓝[≠] 0)
      (𝓝 (Real.log (Real.sqrt τ.im / (2 * π * faltingsEllipticEtaNorm τ ^ 2)))) := by
  have h := (faltingsEllipticTorusGreen_sub_log_tendsto hτ).neg
  have hη := faltingsEllipticEtaNorm_pos hτ
  have hb := Real.sqrt_pos.2 hτ
  have he : -faltingsEllipticGreenSingConst τ =
      Real.log (Real.sqrt τ.im / (2 * π * faltingsEllipticEtaNorm τ ^ 2)) := by
    rw [faltingsEllipticGreenSingConst, ← Real.log_inv, inv_div]
  rw [he] at h
  refine h.congr fun z => ?_
  ring

/-- Faltings' `‖dz‖ := exp(lim_{z → 0}(log|z| - g(0, z)))` (p. 418), read on the torus. -/
def faltingsEllipticDzNorm (τ : ℂ) : ℝ :=
  Real.exp (limUnder (𝓝[≠] (0 : ℂ)) fun z : ℂ => Real.log ‖z‖ - faltingsEllipticTorusGreen τ z)

theorem faltingsEllipticDzNorm_eq {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticDzNorm τ = Real.sqrt τ.im / (2 * π * faltingsEllipticEtaNorm τ ^ 2) := by
  unfold faltingsEllipticDzNorm
  rw [(faltingsElliptic_log_sub_green_tendsto hτ).limUnder_eq]
  have hη := faltingsEllipticEtaNorm_pos hτ
  have hb := Real.sqrt_pos.2 hτ
  exact Real.exp_log (by positivity)

/-- **E04 (torus form)**: `‖dz/√b‖ = (2π)⁻¹ ‖η‖(τ)⁻²`. -/
theorem faltingsEllipticDzNorm_div_sqrt {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticDzNorm τ / Real.sqrt τ.im = (2 * π)⁻¹ * (faltingsEllipticEtaNorm τ ^ 2)⁻¹ := by
  rw [faltingsEllipticDzNorm_eq hτ]
  have hη := faltingsEllipticEtaNorm_pos hτ
  have hb := Real.sqrt_pos.2 hτ
  field_simp

/-! ### E05: `δ` -/

/-- Faltings' `δ(X) = 8(c + log‖dz/√b‖)` with `c = -log‖η‖` (p. 419), on the torus. -/
def faltingsEllipticTorusDelta (τ : ℂ) : ℝ :=
  8 * (-Real.log (faltingsEllipticEtaNorm τ) +
    Real.log (faltingsEllipticDzNorm τ / Real.sqrt τ.im))

/-- **E05 (torus form)**: `δ(X) = -log‖Δ‖(τ) - 8 log(2π)`. -/
theorem faltingsEllipticTorusDelta_eq {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticTorusDelta τ = -Real.log (faltingsEllipticDeltaNorm τ) - 8 * Real.log (2 * π) := by
  have hη := faltingsEllipticEtaNorm_pos hτ
  unfold faltingsEllipticTorusDelta faltingsEllipticDeltaNorm
  rw [faltingsEllipticDzNorm_div_sqrt hτ, Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **The p. 417 identity** at `g = 1`: for `z ∉ ⟨1, τ⟩`,
`‖θ‖(τ, z + (1+τ)/2) = exp(-δ/8) · ‖dz/√b‖ · exp(g_τ(z))`. -/
theorem faltingsEllipticThetaNorm_eq_delta {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : ∀ j k : ℤ, z ≠ j + k * τ) :
    faltingsEllipticThetaNorm τ (z + (1 + τ) / 2) =
      Real.exp (-faltingsEllipticTorusDelta τ / 8) *
        (faltingsEllipticDzNorm τ / Real.sqrt τ.im) *
          Real.exp (faltingsEllipticTorusGreen τ z) := by
  have hη := faltingsEllipticEtaNorm_pos hτ
  have hθ : jacobiTheta₂ (z + (1 + τ) / 2) τ ≠ 0 := by
    rw [add_comm]; exact faltingsElliptic_theta_odd_ne_zero hτ hz
  have hpos := faltingsEllipticThetaNorm_pos hτ hθ
  have hdz : 0 < faltingsEllipticDzNorm τ / Real.sqrt τ.im := by
    rw [faltingsEllipticDzNorm_div_sqrt hτ]; positivity
  unfold faltingsEllipticTorusDelta faltingsEllipticTorusGreen
  rw [show -(8 * (-Real.log (faltingsEllipticEtaNorm τ) +
      Real.log (faltingsEllipticDzNorm τ / Real.sqrt τ.im))) / 8 =
      Real.log (faltingsEllipticEtaNorm τ) - Real.log (faltingsEllipticDzNorm τ / Real.sqrt τ.im)
      by ring, Real.exp_sub, Real.exp_sub, Real.exp_log hη, Real.exp_log hdz, Real.exp_log hpos]
  have hd0 : faltingsEllipticDzNorm τ ≠ 0 := by
    intro h; rw [h, zero_div] at hdz; exact lt_irrefl _ hdz
  have hb : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  field_simp

end ArithCoh.Faltings.Elliptic
