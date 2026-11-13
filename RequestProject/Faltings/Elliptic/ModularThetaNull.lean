module

public import RequestProject.Faltings.Elliptic.ModularDelta

/-!
# The theta-null identities of Faltings p. 417 (roadmap row E06 (a), (b), milestone M20a)

With `θ(τ, z) = jacobiTheta₂ z τ` and `Δ = η²⁴`, for `Im τ > 0`:

* (a) `[exp(πiτ/4) · θ(τ,0) θ(τ,1/2) θ(τ,τ/2)]^8 = 2^8 · Δ(τ)`
  (`faltingsElliptic_thetaNull_identity`), from Jacobi's
  `exp(πiτ/4) · θ(τ,0) θ(τ,1/2) θ(τ,τ/2) = 2 η(τ)^3` (`faltingsElliptic_jacobi_thetaNull`);
* (b) `(exp(πiτ/4) · ∂θ/∂z(τ, (1+τ)/2))^8 = (2π)^8 · Δ(τ)`
  (`faltingsElliptic_thetaPrime_identity`), from Jacobi's derivative formula
  `exp(πiτ/4) · ∂θ/∂z(τ, (1+τ)/2) = 2πi · η(τ)^3` (`faltingsElliptic_jacobi_thetaPrime`).

Faltings proves these by noting that both sides are cusp forms of weight 12. We prove the
unpowered Jacobi identities directly from the Jacobi triple product
(`RequestProject.Jorgenson.ForwardJacobiTripleProduct`, vendored byte-identically from
`origin/jorgenson/branch`) and Euler's identity `∏(1 + x^n) ∏(1 - x^{2n-1}) = 1`; the
derivative at the odd half-period comes from the factorisation
`θ(τ, (1+τ)/2 + u) = (1 - e^{-2πiu}) · F(u)` with `F` continuous.
-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Real

namespace ArithCoh.Faltings.Elliptic

open ArithCoh.Jorgenson.ForwardJacobi

theorem faltingsElliptic_eulerE_ne_zero {r : ℂ} (hr : ‖r‖ < 1) : eulerE r ≠ 0 := by
  unfold eulerE
  have h := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(r ^ (n + 1)))
    (fun n => by
      rw [← sub_eq_add_neg, sub_ne_zero]
      intro h
      have : ‖r ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (by omega)
      rw [← h, norm_one] at this
      exact lt_irrefl _ this)
    (by
      simp only [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hr))
  simpa [sub_eq_add_neg] using h

/-- Euler: `∏(1 + q^{2m+1}) ∏(1 - q^{2m+1}) ∏(1 + q^{2m+2}) = 1` for `‖q‖ < 1`. -/
theorem faltingsElliptic_euler_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 + q ^ (2 * m + 1))) * (∏' m : ℕ, (1 - q ^ (2 * m + 1))) *
      (∏' m : ℕ, (1 + q ^ (2 * m + 2))) = 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hq4 : ‖(q ^ 2) ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (q ^ 2)]
  have hp : Multipliable (fun m : ℕ => 1 + q ^ (2 * m + 1)) := by
    refine (multipliable_one_add_geom q (q ^ 2) hq2 0).congr (fun n => ?_)
    rw [add_zero, ← pow_mul, pow_succ]; ring
  have hm : Multipliable (fun m : ℕ => 1 - q ^ (2 * m + 1)) := by
    refine (multipliable_one_add_geom (-q) (q ^ 2) hq2 0).congr (fun n => ?_)
    rw [add_zero, ← pow_mul, pow_succ]; ring
  have hPP : (∏' m : ℕ, (1 + q ^ (2 * m + 1))) * (∏' m : ℕ, (1 - q ^ (2 * m + 1))) =
      ∏' m : ℕ, (1 - (q ^ 2) ^ (2 * m + 1)) := by
    rw [← hp.tprod_mul hm]
    congr 1
    funext m
    rw [← pow_mul]
    ring
  have hsplit := eulerE_split (q ^ 2) hq2
  have hsq := eulerE_sq_mul q hq
  have h4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [h4] at hsplit
  have hne := faltingsElliptic_eulerE_ne_zero (r := q ^ 4) (by rwa [← h4])
  rw [hPP]
  rw [hsplit] at hsq
  have : ((∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 2))) - 1) *
      eulerE (q ^ 4) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hne

/-- **Jacobi**: `e^{πiτ/4} θ(τ,0) θ(τ,1/2) θ(τ,τ/2) = 2 η(τ)^3`. -/
theorem faltingsElliptic_jacobi_thetaNull {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (π * I * τ / 4) * jacobiTheta₂ 0 τ * jacobiTheta₂ (1 / 2) τ * jacobiTheta₂ (τ / 2) τ =
      2 * ModularForm.eta τ ^ 3 := by
  have hq := norm_jq_lt_one hτ
  have he := faltingsElliptic_euler_identity hq
  rw [theta_zero_eq hτ, theta_half_eq hτ, theta_tau_half_eq hτ, eta_tau]
  have hc : cexp (π * I * τ / 4) = cexp (2 * π * I * τ / 24) ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hc]
  linear_combination (2 * cexp (2 * π * I * τ / 24) ^ 3 * eulerE (jq τ ^ 2) ^ 3 *
    ((∏' m : ℕ, (1 + jq τ ^ (2 * m + 1))) * (∏' m : ℕ, (1 - jq τ ^ (2 * m + 1))) *
      (∏' m : ℕ, (1 + jq τ ^ (2 * m + 2))) + 1)) * he

/-- **E06 (a)**: `[e^{πiτ/4} θ(τ,0) θ(τ,1/2) θ(τ,τ/2)]^8 = 2^8 Δ(τ)`. -/
theorem faltingsElliptic_thetaNull_identity {τ : ℂ} (hτ : 0 < τ.im) :
    (cexp (π * I * τ / 4) * jacobiTheta₂ 0 τ * jacobiTheta₂ (1 / 2) τ *
        jacobiTheta₂ (τ / 2) τ) ^ 8 = 2 ^ 8 * faltingsEllipticDelta τ := by
  rw [faltingsElliptic_jacobi_thetaNull hτ, faltingsEllipticDelta, mul_pow, ← pow_mul]

/-! ### The derivative at the odd half-period -/

/-- Continuity at `0` of `u ↦ ∏(1 + c(u) r^{m+1})`. -/
theorem faltingsElliptic_continuousAt_tprod_geom {c : ℂ → ℂ} (hc : Continuous c) {r : ℂ}
    (hr : ‖r‖ < 1) : ContinuousAt (fun u => ∏' m : ℕ, (1 + c u * r ^ (m + 1))) 0 := by
  set K := Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hu : Summable fun n : ℕ => C * ‖r‖ ^ (n + 1) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hr)).mul_left C
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖c x * r ^ (n + 1)‖ ≤ C * ‖r‖ ^ (n + 1) := by
    refine Eventually.of_forall fun n x hx => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
  have hP := Summable.hasProdUniformlyOn_nat_one_add (f := fun n x => c x * r ^ (n + 1)) hK hu hb
    (fun n => by fun_prop)
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hP
  have hcont := hP.continuousOn (Eventually.of_forall fun s => by fun_prop).frequently
  exact hcont.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)

/-- The two halves of the triple-product factor at `z = (1+τ)/2 + u`. -/
theorem faltingsElliptic_jtpFactor_odd (τ u : ℂ) (m : ℕ) :
    jtpFactor ((1 + τ) / 2 + u) τ m =
      (1 + (-cexp (2 * π * I * u)) * (jq τ ^ 2) ^ (m + 1)) *
        (1 - jq τ ^ (2 * m) * cexp (-(2 * π * I * u))) := by
  unfold jtpFactor
  rw [← pow_mul, jq_pow, jq_pow]
  have h1 : π * I * τ * (2 * (m : ℂ) + 1) + 2 * π * I * ((1 + τ) / 2 + u) =
      (π * I * τ * ((2 * (m + 1) : ℕ) : ℂ) + 2 * π * I * u) + π * I := by push_cast; ring
  have h2 : π * I * τ * (2 * (m : ℂ) + 1) - 2 * π * I * ((1 + τ) / 2 + u) =
      (π * I * τ * ((2 * m : ℕ) : ℂ) + -(2 * π * I * u)) - π * I := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_add,
    Complex.exp_add]
  ring

/-- The cofactor `F(u)` in `θ(τ, (1+τ)/2 + u) = (1 - e^{-2πiu}) F(u)`. -/
def faltingsEllipticOddCofactor (τ u : ℂ) : ℂ :=
  eulerE (jq τ ^ 2) * (∏' m : ℕ, (1 + (-cexp (2 * π * I * u)) * (jq τ ^ 2) ^ (m + 1))) *
    ∏' m : ℕ, (1 + (-cexp (-(2 * π * I * u))) * (jq τ ^ 2) ^ (m + 1))

theorem faltingsElliptic_theta_odd_factor {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    jacobiTheta₂ ((1 + τ) / 2 + u) τ =
      (1 - cexp (-(2 * π * I * u))) * faltingsEllipticOddCofactor τ u := by
  have hq2 : ‖jq τ ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (jq τ), norm_jq_lt_one hτ]
  have ha := multipliable_one_add_geom (-cexp (2 * π * I * u)) (jq τ ^ 2) hq2 1
  have hb1 := multipliable_one_add_geom (-cexp (-(2 * π * I * u))) (jq τ ^ 2) hq2 1
  have hb : Multipliable fun m : ℕ => 1 - jq τ ^ (2 * m) * cexp (-(2 * π * I * u)) := by
    refine (multipliable_one_add_geom (-cexp (-(2 * π * I * u))) (jq τ ^ 2) hq2 0).congr
      fun n => ?_
    rw [add_zero, ← pow_mul]; ring
  have hb1' : Multipliable fun m : ℕ => 1 - jq τ ^ (2 * (m + 1)) * cexp (-(2 * π * I * u)) := by
    refine hb1.congr fun n => ?_
    rw [← pow_mul]; ring_nf
  rw [jacobi_triple_product _ hτ, jtpEuler_eq]
  simp_rw [faltingsElliptic_jtpFactor_odd]
  rw [ha.tprod_mul hb,
    tprod_eq_zero_mul' (f := fun m : ℕ => 1 - jq τ ^ (2 * m) * cexp (-(2 * π * I * u))) hb1']
  unfold faltingsEllipticOddCofactor
  have hB : (∏' m : ℕ, (1 - jq τ ^ (2 * (m + 1)) * cexp (-(2 * π * I * u)))) =
      ∏' m : ℕ, (1 + (-cexp (-(2 * π * I * u))) * (jq τ ^ 2) ^ (m + 1)) := by
    congr 1; funext m; rw [← pow_mul]; ring
  rw [hB]
  simp only [mul_zero, pow_zero, one_mul]
  ring

theorem faltingsEllipticOddCofactor_zero (τ : ℂ) :
    faltingsEllipticOddCofactor τ 0 = eulerE (jq τ ^ 2) ^ 3 := by
  unfold faltingsEllipticOddCofactor eulerE
  simp only [mul_zero, neg_zero, Complex.exp_zero]
  have : ∀ m : ℕ, (1 + -1 * (jq τ ^ 2) ^ (m + 1)) = 1 - (jq τ ^ 2) ^ (m + 1) := fun m => by ring
  simp_rw [this]
  ring

theorem faltingsEllipticOddCofactor_continuousAt (τ : ℂ) (hτ : 0 < τ.im) :
    ContinuousAt (faltingsEllipticOddCofactor τ) 0 := by
  have hq2 : ‖jq τ ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (jq τ), norm_jq_lt_one hτ]
  have h1 := faltingsElliptic_continuousAt_tprod_geom
    (c := fun u => -cexp (2 * π * I * u)) (by fun_prop) hq2
  have h2 := faltingsElliptic_continuousAt_tprod_geom
    (c := fun u => -cexp (-(2 * π * I * u))) (by fun_prop) hq2
  exact (continuousAt_const.mul h1).mul h2

/-- **Jacobi's derivative formula**: `θ'(τ, (1+τ)/2) = 2πi · E(q²)³`, `q = e^{πiτ}`. -/
theorem faltingsElliptic_deriv_theta_odd_eq {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2) = 2 * π * I * eulerE (jq τ ^ 2) ^ 3 := by
  set z₀ := (1 + τ) / 2
  have hD := hasDerivAt_jacobiTheta₂_fst z₀ hτ
  rw [hD.deriv]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hD
  -- `g(u) = 1 - e^{-2πiu}` has derivative `2πi` at `0`.
  have hg : HasDerivAt (fun u : ℂ => 1 - cexp (-(2 * π * I * u))) (2 * π * I) 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).neg).cexp.const_sub 1
    simpa using h
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg
  have hF := (faltingsEllipticOddCofactor_continuousAt τ hτ).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hprod := hg.mul hF
  have hz₀ : jacobiTheta₂ z₀ τ = 0 := by
    have := faltingsElliptic_theta_odd_factor hτ 0
    rw [add_zero] at this
    rw [this]
    simp
  have heq : (fun t : ℂ => t⁻¹ • (jacobiTheta₂ (z₀ + t) τ - jacobiTheta₂ z₀ τ)) =
      fun t => (t⁻¹ • ((1 - cexp (-(2 * π * I * (0 + t)))) - (1 - cexp (-(2 * π * I * 0))))) *
        faltingsEllipticOddCofactor τ t := by
    funext t
    rw [hz₀, faltingsElliptic_theta_odd_factor hτ t]
    simp only [smul_eq_mul, zero_add, mul_zero, neg_zero, Complex.exp_zero, sub_self, sub_zero]
    ring
  rw [heq] at hD
  rw [tendsto_nhds_unique hD hprod, faltingsEllipticOddCofactor_zero]

/-- **Jacobi**: `e^{πiτ/4} · ∂θ/∂z(τ, (1+τ)/2) = 2πi · η(τ)^3`. -/
theorem faltingsElliptic_jacobi_thetaPrime {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (π * I * τ / 4) * deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2) =
      2 * π * I * ModularForm.eta τ ^ 3 := by
  rw [faltingsElliptic_deriv_theta_odd_eq hτ, eta_tau]
  have hc : cexp (π * I * τ / 4) = cexp (2 * π * I * τ / 24) ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hc]
  ring

/-- **E06 (b)**: `(e^{πiτ/4} · ∂θ/∂z(τ, (1+τ)/2))^8 = (2π)^8 Δ(τ)`. -/
theorem faltingsElliptic_thetaPrime_identity {τ : ℂ} (hτ : 0 < τ.im) :
    (cexp (π * I * τ / 4) * deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2)) ^ 8 =
      (2 * π) ^ 8 * faltingsEllipticDelta τ := by
  rw [faltingsElliptic_jacobi_thetaPrime hτ, faltingsEllipticDelta]
  have hI : I ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, Complex.I_pow_four, one_pow]
  rw [show (2 * π * I * ModularForm.eta τ ^ 3) ^ 8 =
      (2 * π) ^ 8 * I ^ 8 * ModularForm.eta τ ^ 24 by ring, hI, mul_one]

end ArithCoh.Faltings.Elliptic
