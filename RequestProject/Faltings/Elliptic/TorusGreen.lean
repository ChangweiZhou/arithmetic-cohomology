module

public import RequestProject.Faltings.Elliptic.ModularThetaNull
public import RequestProject.Faltings.Elliptic.ModularThetaNorm
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The explicit Green function of `C/⟨1, τ⟩` (rows E03, E04, E05, E07; milestone M20b)

Faltings, Lemma of §7 (p. 417): on `X = C/⟨1, τ⟩`, `τ = a + ib`,
`g(0, z) = log‖θ‖(τ, z + (1+τ)/2) - log‖η‖(τ)`.
Following decision 11 we define this explicit function `faltingsEllipticTorusGreen τ` (`g_τ`)
and prove its properties on the torus; the identification with `complexFibreMultiplicativeGreen`
on an elliptic `X_w` is M20d.

Main results (all for `Im τ > 0`):
* zeros of `θ`: `θ(τ, z) = 0 ↔ z ∈ (1+τ)/2 + ⟨1, τ⟩` (`faltingsElliptic_jacobiTheta₂_eq_zero_iff`);
* E03 (torus form): `g_τ` is `⟨1, τ⟩`-periodic and symmetric, has curvature the flat measure,
  `Δ g_τ = -2π/b` off the lattice (Mathlib's `Δ = ∂ₓ² + ∂ᵧ²`; i.e. Faltings'
  `-(b/2π)(∂ₓ² + ∂ᵧ²) g_τ = 1`), and a logarithmic singularity at `0`:
  `g_τ(z) - log|z| → log(2π ‖η‖² / √b)`;
* E07 (half periods): `g(1/2) + g(τ/2) + g((1+τ)/2) = log 2` (from E06 (a)); the normalization
  `∫ g_τ dμ = 0` is in `TorusGreenNormalization.lean`;
* E04 (torus form): `log‖dz‖ := lim_{z→0}(log|z| - g_τ(z))` exists and `‖dz/√b‖ = (2π)⁻¹ ‖η‖⁻²`;
* E05 (torus form): with `c = -log‖η‖` and `δ := 8(c + log‖dz/√b‖)`,
  `δ = -log‖Δ‖ - 8 log 2π`, and `‖θ‖(τ, z + (1+τ)/2) = exp(-δ/8) ‖dz/√b‖ exp(g_τ(z))`.
-/

@[expose] public noncomputable section

open Complex Filter Topology InnerProductSpace Laplacian
open scoped Real

namespace ArithCoh.Faltings.Elliptic

open ArithCoh.Jorgenson.ForwardJacobi

/-! ### Zeros of `θ` -/

theorem faltingsElliptic_cexp_two_pi_I_eq_one {w : ℂ} (h : cexp (2 * π * I * w) = 1) :
    ∃ k : ℤ, w = k := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : 2 * π * I * w = 2 * π * I * n := by rw [hn]; ring
  exact mul_left_cancel₀ hpi this

theorem faltingsElliptic_jq_sq_pow (τ : ℂ) (m : ℕ) :
    (jq τ ^ 2) ^ (m + 1) = cexp (2 * π * I * ((m + 1 : ℕ) * τ)) := by
  rw [← pow_mul, jq_pow]
  congr 1
  push_cast
  ring

theorem faltingsElliptic_tprod_geom_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ)
    (hc : ∀ m : ℕ, 1 + c * (jq τ ^ 2) ^ (m + 1) ≠ 0) :
    ∏' m : ℕ, (1 + c * (jq τ ^ 2) ^ (m + 1)) ≠ 0 := by
  have h1 : ‖jq τ‖ ^ 2 < 1 := by nlinarith [norm_nonneg (jq τ), norm_jq_lt_one hτ]
  have hs : Summable (fun m : ℕ => ‖c‖ * (‖jq τ‖ ^ 2) ^ (m + 1)) := by
    have := (summable_geometric_of_lt_one (by positivity) h1).mul_left (‖c‖ * ‖jq τ‖ ^ 2)
    exact this.congr fun m => by ring
  refine tprod_one_add_ne_zero_of_summable (f := fun m : ℕ => c * (jq τ ^ 2) ^ (m + 1)) hc ?_
  exact hs.congr fun m => by simp only [norm_mul, norm_pow]

/-- `θ(τ, (1+τ)/2 + u) ≠ 0` for `u ∉ ⟨1, τ⟩`. -/
theorem faltingsElliptic_theta_odd_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ}
    (hu : ∀ j k : ℤ, u ≠ j + k * τ) : jacobiTheta₂ ((1 + τ) / 2 + u) τ ≠ 0 := by
  have hq := norm_jq_lt_one hτ
  have hq2 : ‖jq τ ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (jq τ)]
  rw [faltingsElliptic_theta_odd_factor hτ u]
  unfold faltingsEllipticOddCofactor
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero (faltingsElliptic_eulerE_ne_zero hq2) ?_) ?_)
  · intro h
    have h1 : cexp (2 * π * I * (-u)) = 1 := by
      rw [show 2 * π * I * (-u) = -(2 * π * I * u) by ring]; linear_combination -h
    obtain ⟨k, hk⟩ := faltingsElliptic_cexp_two_pi_I_eq_one h1
    exact hu (-k) 0 (by push_cast; linear_combination -hk)
  · refine faltingsElliptic_tprod_geom_ne_zero hτ _ fun m h => ?_
    rw [faltingsElliptic_jq_sq_pow] at h
    have h1 : cexp (2 * π * I * (u + (m + 1 : ℕ) * τ)) = 1 := by
      rw [mul_add, Complex.exp_add]; linear_combination -h
    obtain ⟨k, hk⟩ := faltingsElliptic_cexp_two_pi_I_eq_one h1
    exact hu k (-((m + 1 : ℕ) : ℤ)) (by push_cast at hk ⊢; linear_combination hk)
  · refine faltingsElliptic_tprod_geom_ne_zero hτ _ fun m h => ?_
    rw [faltingsElliptic_jq_sq_pow] at h
    have h1 : cexp (2 * π * I * (-u + (m + 1 : ℕ) * τ)) = 1 := by
      rw [mul_add, Complex.exp_add, show 2 * π * I * (-u) = -(2 * π * I * u) by ring]
      linear_combination -h
    obtain ⟨k, hk⟩ := faltingsElliptic_cexp_two_pi_I_eq_one h1
    exact hu (-k) ((m + 1 : ℕ) : ℤ) (by push_cast at hk ⊢; linear_combination -hk)

theorem faltingsElliptic_jacobiTheta₂_odd_lattice {τ : ℂ} (j k : ℤ)
    (h : jacobiTheta₂ ((1 + τ) / 2) τ = 0) :
    jacobiTheta₂ ((1 + τ) / 2 + (j + k * τ)) τ = 0 := by
  -- quasi-periodicity: `θ(z ± nτ) = 0` and `θ(z + n) = θ(z)`
  have hper : ∀ (n : ℕ) (z : ℂ), jacobiTheta₂ z τ = 0 → jacobiTheta₂ (z + n * τ) τ = 0 ∧
      jacobiTheta₂ (z - n * τ) τ = 0 := by
    intro n
    induction n with
    | zero => intro z hz; simp [hz]
    | succ n ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      constructor
      · have := jacobiTheta₂_add_left' (z + n * τ) τ
        rw [h1, mul_zero] at this
        push_cast
        rw [show z + (n + 1) * τ = z + n * τ + τ by ring, this]
      · have := jacobiTheta₂_add_left' (z - (n + 1 : ℕ) * τ) τ
        rw [show z - ((n + 1 : ℕ) : ℂ) * τ + τ = z - n * τ by push_cast; ring, h2] at this
        rcases mul_eq_zero.1 this.symm with h | h
        · exact absurd h (Complex.exp_ne_zero _)
        · exact h
  have h1 : ∀ (m : ℕ) (w : ℂ), jacobiTheta₂ (w + m) τ = jacobiTheta₂ w τ := by
    intro m; induction m with
    | zero => intro w; simp
    | succ m ih => intro w; push_cast; rw [← add_assoc, jacobiTheta₂_add_left, ih]
  have hint : ∀ (n : ℤ) (z : ℂ), jacobiTheta₂ z τ = 0 → jacobiTheta₂ (z + n) τ = 0 := by
    intro n z hz
    rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
    · push_cast; rw [h1, hz]
    · have := h1 m (z - m)
      push_cast
      rw [sub_add_cancel] at this
      rw [← sub_eq_add_neg, ← this, hz]
  rw [show (1 + τ) / 2 + ((j : ℂ) + k * τ) = ((1 + τ) / 2 + k * τ) + j by ring]
  apply hint
  rcases k.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · push_cast; exact (hper m _ h).1
  · push_cast; rw [neg_mul, ← sub_eq_add_neg]; exact (hper m _ h).2

/-- `θ(τ, (1+τ)/2) = 0`. -/
theorem faltingsElliptic_theta_odd_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ ((1 + τ) / 2) τ = 0 := by
  have := faltingsElliptic_theta_odd_factor hτ 0
  rw [add_zero] at this
  rw [this]
  simp

/-- **Zeros of `θ`**: `θ(τ, z) = 0` iff `z ∈ (1+τ)/2 + ⟨1, τ⟩`. -/
theorem faltingsElliptic_jacobiTheta₂_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ = 0 ↔ ∃ j k : ℤ, z = (1 + τ) / 2 + (j + k * τ) := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have := faltingsElliptic_theta_odd_ne_zero hτ (u := z - (1 + τ) / 2) (fun j k hjk =>
      hne j k (by rw [← hjk]; ring))
    rw [show (1 + τ) / 2 + (z - (1 + τ) / 2) = z by ring] at this
    exact this h
  · rintro ⟨j, k, rfl⟩
    exact faltingsElliptic_jacobiTheta₂_odd_lattice j k (faltingsElliptic_theta_odd_zero hτ)

/-! ### The Green function `g_τ` -/

/-- Faltings' `g(0, z) = log‖θ‖(τ, z + (1+τ)/2) - log‖η‖(τ)` (p. 417). -/
def faltingsEllipticTorusGreen (τ z : ℂ) : ℝ :=
  Real.log (faltingsEllipticThetaNorm τ (z + (1 + τ) / 2)) - Real.log (faltingsEllipticEtaNorm τ)

/-- Faltings' two-variable `g(z₁, z₂) = g(z₁ - z₂, 0)` (Lemma (a)). -/
def faltingsEllipticTorusGreen₂ (τ z₁ z₂ : ℂ) : ℝ := faltingsEllipticTorusGreen τ (z₁ - z₂)

theorem faltingsEllipticTorusGreen_add_one (τ z : ℂ) :
    faltingsEllipticTorusGreen τ (z + 1) = faltingsEllipticTorusGreen τ z := by
  unfold faltingsEllipticTorusGreen
  rw [show z + 1 + (1 + τ) / 2 = z + (1 + τ) / 2 + 1 by ring, faltingsEllipticThetaNorm_add_one]

theorem faltingsEllipticTorusGreen_add_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    faltingsEllipticTorusGreen τ (z + τ) = faltingsEllipticTorusGreen τ z := by
  unfold faltingsEllipticTorusGreen
  rw [show z + τ + (1 + τ) / 2 = z + (1 + τ) / 2 + τ by ring,
    faltingsEllipticThetaNorm_add_tau hτ]

theorem faltingsEllipticThetaNorm_neg (τ w : ℂ) :
    faltingsEllipticThetaNorm τ (-w) = faltingsEllipticThetaNorm τ w := by
  unfold faltingsEllipticThetaNorm
  rw [jacobiTheta₂_neg_left]
  simp

/-- `g_τ(-z) = g_τ(z)`; hence `g(z₁, z₂) = g(z₂, z₁)`. -/
theorem faltingsEllipticTorusGreen_neg {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    faltingsEllipticTorusGreen τ (-z) = faltingsEllipticTorusGreen τ z := by
  unfold faltingsEllipticTorusGreen
  congr 2
  rw [show -z + (1 + τ) / 2 = -(z + (1 + τ) / 2) + 1 + τ by ring,
    faltingsEllipticThetaNorm_add_tau hτ, faltingsEllipticThetaNorm_add_one,
    faltingsEllipticThetaNorm_neg]

theorem faltingsEllipticTorusGreen₂_symm {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ) :
    faltingsEllipticTorusGreen₂ τ z₁ z₂ = faltingsEllipticTorusGreen₂ τ z₂ z₁ := by
  unfold faltingsEllipticTorusGreen₂
  rw [← faltingsEllipticTorusGreen_neg hτ, neg_sub]

theorem faltingsEllipticEtaNorm_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < faltingsEllipticEtaNorm τ :=
  mul_pos (Real.rpow_pos_of_pos hτ _) (norm_pos_iff.2 (ModularForm.eta_ne_zero hτ))

theorem faltingsEllipticThetaNorm_pos {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ}
    (hw : jacobiTheta₂ w τ ≠ 0) : 0 < faltingsEllipticThetaNorm τ w := by
  unfold faltingsEllipticThetaNorm
  have := Real.rpow_pos_of_pos hτ (1 / 4 : ℝ)
  have := norm_pos_iff.2 hw
  positivity

/-- On the complement of the zeros, `log‖θ‖` splits into its three parts. -/
theorem faltingsElliptic_log_thetaNorm_eq {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ}
    (hw : jacobiTheta₂ w τ ≠ 0) :
    Real.log (faltingsEllipticThetaNorm τ w) =
      Real.log (τ.im ^ (1 / 4 : ℝ)) - π * w.im ^ 2 / τ.im + Real.log ‖jacobiTheta₂ w τ‖ := by
  unfold faltingsEllipticThetaNorm
  have h1 := Real.rpow_pos_of_pos hτ (1 / 4 : ℝ)
  have h2 := norm_pos_iff.2 hw
  rw [Real.log_mul (by positivity) h2.ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-! ### The curvature: `Δ g_τ = -2π/b` off the lattice -/

theorem faltingsElliptic_laplacian_im_sq (c : ℝ) (z : ℂ) :
    Δ (fun w : ℂ => (w.im + c) ^ 2) z = 2 := by
  have hD : ∀ w : ℂ, HasFDerivAt (fun w : ℂ => (w.im + c) ^ 2)
      ((2 * (w.im + c)) • (Complex.imCLM : ℂ →L[ℝ] ℝ)) w := by
    intro w
    have h := ((Complex.imCLM.hasFDerivAt (x := w)).add_const c).pow 2
    refine h.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.imCLM_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    norm_num
  have hfd : fderiv ℝ (fun w : ℂ => (w.im + c) ^ 2) =
      fun w => (2 * (w.im + c)) • (Complex.imCLM : ℂ →L[ℝ] ℝ) := by
    funext w; exact (hD w).fderiv
  have hD2 : HasFDerivAt (fun w : ℂ => (2 * (w.im + c)) • (Complex.imCLM : ℂ →L[ℝ] ℝ))
      (((2 : ℝ) • (Complex.imCLM : ℂ →L[ℝ] ℝ)).smulRight (Complex.imCLM : ℂ →L[ℝ] ℝ)) z := by
    have h := ((Complex.imCLM.hasFDerivAt (x := z)).add_const c).const_mul 2
    exact h.smul_const (Complex.imCLM : ℂ →L[ℝ] ℝ)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, hfd, hD2.fderiv]
  simp

theorem faltingsElliptic_contDiff_im_sq (c : ℝ) :
    ContDiff ℝ 2 (fun w : ℂ => (w.im + c) ^ 2) :=
  ((Complex.imCLM.contDiff).add contDiff_const).pow 2

/-- **Curvature of `g_τ`** (E03, torus form): off the lattice, `(∂ₓ² + ∂ᵧ²) g_τ = -2π/b`,
i.e. `-(b/2π)(∂ₓ² + ∂ᵧ²) g_τ = 1`: the curvature is the flat measure `dx dy/b`. -/
theorem faltingsEllipticTorusGreen_laplacian {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : ∀ j k : ℤ, z ≠ j + k * τ) :
    Δ (faltingsEllipticTorusGreen τ) z = -2 * π / τ.im := by
  set z₀ := (1 + τ) / 2
  have hθz : jacobiTheta₂ (z₀ + z) τ ≠ 0 := faltingsElliptic_theta_odd_ne_zero hτ hz
  have hθd : Differentiable ℂ (fun w : ℂ => jacobiTheta₂ (w + z₀) τ) := fun w =>
    (differentiableAt_jacobiTheta₂_fst (w + z₀) hτ).comp w
      ((differentiableAt_id).add_const z₀)
  have hcont : Continuous (fun w : ℂ => jacobiTheta₂ (w + z₀) τ) := hθd.continuous
  have hθz' : jacobiTheta₂ (z + z₀) τ ≠ 0 := by rwa [add_comm]
  have hev : ∀ᶠ w in 𝓝 z, jacobiTheta₂ (w + z₀) τ ≠ 0 :=
    hcont.continuousAt.eventually_ne hθz'
  set q : ℂ → ℝ := fun w => (w.im + τ.im / 2) ^ 2
  have hsplit : faltingsEllipticTorusGreen τ =ᶠ[𝓝 z] fun w =>
      (Real.log (τ.im ^ (1 / 4 : ℝ)) - Real.log (faltingsEllipticEtaNorm τ)) +
        (((-(π / τ.im)) • q) w + Real.log ‖jacobiTheta₂ (w + z₀) τ‖) := by
    filter_upwards [hev] with w hw
    unfold faltingsEllipticTorusGreen
    rw [faltingsElliptic_log_thetaNorm_eq hτ hw]
    have hz0im : (w + z₀).im = w.im + τ.im / 2 := by simp [z₀]
    rw [hz0im]
    simp only [Pi.smul_apply, q, smul_eq_mul]
    ring
  have hharm : HarmonicAt (fun w : ℂ => Real.log ‖jacobiTheta₂ (w + z₀) τ‖) z :=
    (hθd.analyticAt z).harmonicAt_log_norm hθz'
  have hq2 : ContDiffAt ℝ 2 q z := (faltingsElliptic_contDiff_im_sq _).contDiffAt
  rw [(laplacian_congr_nhds hsplit).eq_of_nhds]
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ =>
      Real.log (τ.im ^ (1 / 4 : ℝ)) - Real.log (faltingsEllipticEtaNorm τ)) z := contDiffAt_const
  have hqs : ContDiffAt ℝ 2 ((-(π / τ.im)) • q) z :=
    show ContDiffAt ℝ 2 (fun y => (-(π / τ.im)) • q y) z from hq2.const_smul _
  have h1 := hc.laplacian_add (hqs.add hharm.1)
  have h2 := hqs.laplacian_add hharm.1
  simp only [Pi.add_def] at h1 h2
  rw [h1, h2]
  have h3 : Δ ((-(π / τ.im)) • q) z = (-(π / τ.im)) • Δ q z :=
    laplacian_smul (-(π / τ.im) : ℝ) hq2
  rw [h3, faltingsElliptic_laplacian_im_sq, hharm.2.self_of_nhds]
  have hc0 : Δ (fun _ : ℂ =>
      Real.log (τ.im ^ (1 / 4 : ℝ)) - Real.log (faltingsEllipticEtaNorm τ)) z = 0 := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_const_of_ne (two_ne_zero : (2 : ℕ) ≠ 0)]
  rw [hc0]
  simp only [Pi.zero_apply, smul_eq_mul]
  ring

/-! ### The logarithmic singularity at `0` -/

/-- `θ(τ, (1+τ)/2 + u)/u → θ'(τ, (1+τ)/2)`. -/
theorem faltingsElliptic_tendsto_theta_odd_div {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun u : ℂ => jacobiTheta₂ ((1 + τ) / 2 + u) τ / u) (𝓝[≠] 0)
      (𝓝 (deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2))) := by
  have hD := hasDerivAt_jacobiTheta₂_fst ((1 + τ) / 2) hτ
  rw [hD.deriv]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hD
  refine hD.congr fun t => ?_
  rw [faltingsElliptic_theta_odd_zero hτ, sub_zero, smul_eq_mul]
  ring

/-- `|θ'(τ, (1+τ)/2)| = 2π |η(τ)|³ e^{πb/4}`. -/
theorem faltingsElliptic_norm_thetaPrime {τ : ℂ} (hτ : 0 < τ.im) :
    ‖deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2)‖ =
      2 * π * ‖ModularForm.eta τ‖ ^ 3 * Real.exp (π * τ.im / 4) := by
  have h := congrArg norm (faltingsElliptic_jacobi_thetaPrime hτ)
  rw [norm_mul, Complex.norm_exp] at h
  have hre : (π * I * τ / 4).re = -(π * τ.im / 4) := by
    simp [Complex.mul_re]; ring
  rw [hre] at h
  have h2 : ‖(2 * π * I : ℂ) * ModularForm.eta τ ^ 3‖ = 2 * π * ‖ModularForm.eta τ‖ ^ 3 := by
    rw [norm_mul, norm_pow]; simp [abs_of_pos Real.pi_pos]
  rw [h2] at h
  have he : Real.exp (-(π * τ.im / 4)) * Real.exp (π * τ.im / 4) = 1 := by
    rw [← Real.exp_add]; simp
  calc ‖deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2)‖
      = (Real.exp (-(π * τ.im / 4)) * Real.exp (π * τ.im / 4)) *
          ‖deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2)‖ := by rw [he, one_mul]
    _ = _ := by rw [mul_comm (Real.exp _) (Real.exp _), mul_assoc, h]; ring

/-- Nonzero points of norm `< min 1 b` are not in `⟨1, τ⟩`. -/
theorem faltingsElliptic_small_not_mem_lattice {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ‖u‖ < min 1 τ.im) : ∀ j k : ℤ, u ≠ j + k * τ := by
  intro j k h
  have him : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
  have hre : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have h1 : ‖u‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have h2 : ‖u‖ < τ.im := lt_of_lt_of_le hu (min_le_right _ _)
  have hui : u.im = k * τ.im := by rw [h]; simp
  have hur : u.re = j + k * τ.re := by rw [h]; simp
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, add_zero] at hur
    have hj : j ≠ 0 := by
      rintro rfl; apply hu0; rw [h]; simp
    have : (1 : ℝ) ≤ |(j : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
    rw [hur] at hre
    linarith
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    rw [hui, abs_mul, abs_of_pos hτ] at him
    nlinarith

/-- The constant `log(2π ‖η‖² / √b)` of the singularity. -/
def faltingsEllipticGreenSingConst (τ : ℂ) : ℝ :=
  Real.log (2 * π * faltingsEllipticEtaNorm τ ^ 2 / Real.sqrt τ.im)

/-- **Logarithmic singularity** (E03, torus form): `g_τ(z) - log|z| → log(2π‖η‖²/√b)`. -/
theorem faltingsEllipticTorusGreen_sub_log_tendsto {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun z : ℂ => faltingsEllipticTorusGreen τ z - Real.log ‖z‖) (𝓝[≠] 0)
      (𝓝 (faltingsEllipticGreenSingConst τ)) := by
  set z₀ := (1 + τ) / 2 with hz₀def
  set D := deriv (fun z => jacobiTheta₂ z τ) z₀
  have hD0 : D ≠ 0 := by
    intro h
    have := faltingsElliptic_norm_thetaPrime hτ
    rw [show deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2) = D from rfl, h, norm_zero] at this
    have hη := norm_pos_iff.2 (ModularForm.eta_ne_zero hτ)
    have := Real.exp_pos (π * τ.im / 4)
    have : 0 < 2 * π * ‖ModularForm.eta τ‖ ^ 3 * Real.exp (π * τ.im / 4) := by positivity
    linarith
  -- the function `u ↦ ‖θ‖(τ, u + z₀) / ‖u‖` tends to `b^{1/4} e^{-πb/4} |D|`
  have hlim := (faltingsElliptic_tendsto_theta_odd_div hτ).norm
  have him : Tendsto (fun u : ℂ => Real.exp (-π * (u + z₀).im ^ 2 / τ.im)) (𝓝[≠] 0)
      (𝓝 (Real.exp (-π * z₀.im ^ 2 / τ.im))) := by
    have hc : Continuous (fun u : ℂ => Real.exp (-π * (u + z₀).im ^ 2 / τ.im)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := (him.const_mul (τ.im ^ (1 / 4 : ℝ))).mul hlim
  have hpos : 0 < τ.im ^ (1 / 4 : ℝ) * Real.exp (-π * z₀.im ^ 2 / τ.im) * ‖D‖ := by
    have := Real.rpow_pos_of_pos hτ (1 / 4 : ℝ)
    have := norm_pos_iff.2 hD0
    positivity
  have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hprod
  have hconst : Real.log (τ.im ^ (1 / 4 : ℝ) * Real.exp (-π * z₀.im ^ 2 / τ.im) * ‖D‖) -
      Real.log (faltingsEllipticEtaNorm τ) = faltingsEllipticGreenSingConst τ := by
    have hz₀ : z₀.im = τ.im / 2 := by simp [z₀]
    have hη := norm_pos_iff.2 (ModularForm.eta_ne_zero hτ)
    have hb4 := Real.rpow_pos_of_pos hτ (1 / 4 : ℝ)
    rw [← Real.log_div hpos.ne' (faltingsEllipticEtaNorm_pos hτ).ne', faltingsEllipticGreenSingConst]
    congr 1
    rw [show D = deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2) from rfl,
      faltingsElliptic_norm_thetaPrime hτ, hz₀, faltingsEllipticEtaNorm]
    have hexp : Real.exp (-π * (τ.im / 2) ^ 2 / τ.im) * Real.exp (π * τ.im / 4) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]; congr 1; field_simp; ring
    have hsq : Real.sqrt τ.im = τ.im ^ (1 / 4 : ℝ) * τ.im ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hτ, Real.sqrt_eq_rpow]; norm_num
    have key : τ.im ^ (1 / 4 : ℝ) * Real.exp (-π * (τ.im / 2) ^ 2 / τ.im) *
        (2 * π * ‖ModularForm.eta τ‖ ^ 3 * Real.exp (π * τ.im / 4)) =
        (2 * π * ‖ModularForm.eta τ‖ ^ 2) * (τ.im ^ (1 / 4 : ℝ) * ‖ModularForm.eta τ‖) := by
      rw [show τ.im ^ (1 / 4 : ℝ) * Real.exp (-π * (τ.im / 2) ^ 2 / τ.im) *
          (2 * π * ‖ModularForm.eta τ‖ ^ 3 * Real.exp (π * τ.im / 4)) =
          (Real.exp (-π * (τ.im / 2) ^ 2 / τ.im) * Real.exp (π * τ.im / 4)) *
            ((2 * π * ‖ModularForm.eta τ‖ ^ 2) * (τ.im ^ (1 / 4 : ℝ) * ‖ModularForm.eta τ‖)) by
        ring, hexp, one_mul]
    rw [hsq, key, mul_div_assoc, div_self (by positivity), mul_one, eq_div_iff (by positivity)]
    ring
  rw [← hconst]
  refine (hlog.sub_const _).congr' ?_
  have hr : 0 < min 1 τ.im := lt_min one_pos hτ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)]
    with u hu hu1
  have hu0 : u ≠ 0 := hu
  have hθ : jacobiTheta₂ (z₀ + u) τ ≠ 0 :=
    faltingsElliptic_theta_odd_ne_zero hτ (faltingsElliptic_small_not_mem_lattice hτ hu0
      (by simpa using hu1))
  have hN := norm_pos_iff.2 hθ
  have hU := norm_pos_iff.2 hu0
  have hA := Real.rpow_pos_of_pos hτ (1 / 4 : ℝ)
  simp only [Function.comp_apply]
  rw [norm_div, ← mul_div_assoc,
    Real.log_div (mul_pos (mul_pos hA (Real.exp_pos _)) hN).ne' hU.ne']
  unfold faltingsEllipticTorusGreen faltingsEllipticThetaNorm
  rw [hz₀def, add_comm u ((1 + τ) / 2)]
  ring

end ArithCoh.Faltings.Elliptic
