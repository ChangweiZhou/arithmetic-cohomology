module

public import RequestProject.Faltings.Elliptic.PortJacobiTripleProduct

/-! **Port log (E lane, M20a).** Ported from `origin/jorgenson/branch` commit
`8d3760cf7fdd46379347272ee126de1cbab99e35`, file `RequestProject/Jorgenson/ForwardJacobiThetaNullEta.lean`.
Changes: namespace `ArithCoh.Jorgenson.ForwardJacobi` ↦ `ArithCoh.Faltings.Elliptic.JacobiPort`,
import paths renamed accordingly, and the unused import `ForwardEllipticPeriodCore` dropped.
Proofs are otherwise byte-identical. -/

/-!
# Theta constants as eta quotients

From the Jacobi triple product (ForwardJacobiTripleProduct) and Euler-product
splittings we prove, for Im τ > 0, with Mathlib's θ = `jacobiTheta₂` and
η = `ModularForm.eta`:

  θ(1/2, τ) · η(τ)               = η(τ/2)²                 (ϑ₀₁)
  e^{πiτ/4} θ(τ/2, τ) · η(τ)     = 2 η(2τ)²                (ϑ₁₀)
  e^{πi/12} θ(0, τ) · η(τ)       = η((τ+1)/2)²             (ϑ₀₀)

Writing E(r) = ∏_{n≥0} (1 - r^{n+1}), the inputs are η(w) = e^{2πiw/24} E(e^{2πiw}),
the even/odd splittings E(r) = ∏(1 - r^{2n+1}) · E(r²),
E(-r) = ∏(1 + r^{2n+1}) · E(r²), and E(r²) ∏(1 + r^{2n+2}) = E(r⁴).
-/

@[expose] public noncomputable section

open Complex Finset Filter Topology Real

namespace ArithCoh.Faltings.Elliptic.JacobiPort

/-- E(r) = ∏ (1 - r^{n+1}). -/
def eulerE (r : ℂ) : ℂ := ∏' n : ℕ, (1 - r ^ (n + 1))

theorem multipliable_one_add_geom (s r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    Multipliable (fun n : ℕ => 1 + s * r ^ (n + k)) := by
  apply Complex.multipliable_one_add_of_summable
  have hg := summable_geometric_of_lt_one (norm_nonneg r) hr
  refine Summable.of_norm ((hg.mul_left (‖s‖ * ‖r‖ ^ k)).congr (fun n => ?_))
  rw [norm_mul, norm_pow, pow_add]
  ring

theorem multipliable_one_sub_pow (r : ℂ) (hr : ‖r‖ < 1) :
    Multipliable (fun n : ℕ => 1 - r ^ (n + 1)) := by
  refine (multipliable_one_add_geom (-1) r hr 1).congr (fun n => ?_)
  ring

/-- E(r) = ∏(1 - r^{2n+1}) · E(r²). -/
theorem eulerE_split (r : ℂ) (hr : ‖r‖ < 1) :
    eulerE r = (∏' n : ℕ, (1 - r ^ (2 * n + 1))) * eulerE (r ^ 2) := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have he : Multipliable (fun k : ℕ => 1 - r ^ (2 * k + 1)) := by
    refine (multipliable_one_add_geom (-r) (r ^ 2) hr2 0).congr (fun n => ?_)
    rw [add_zero, ← pow_mul, pow_succ]; ring
  have ho : Multipliable (fun k : ℕ => 1 - r ^ (2 * k + 1 + 1)) := by
    refine (multipliable_one_sub_pow (r ^ 2) hr2).congr (fun n => ?_)
    rw [← pow_mul]; ring_nf
  have h := tprod_even_mul_odd (f := fun n : ℕ => 1 - r ^ (n + 1)) he ho
  unfold eulerE
  rw [← h]
  congr 1
  congr 1
  funext k
  rw [← pow_mul]; ring_nf

/-- E(-r) = ∏(1 + r^{2n+1}) · E(r²). -/
theorem eulerE_neg_split (r : ℂ) (hr : ‖r‖ < 1) :
    eulerE (-r) = (∏' n : ℕ, (1 + r ^ (2 * n + 1))) * eulerE (r ^ 2) := by
  have hr' : ‖-r‖ < 1 := by rwa [norm_neg]
  rw [eulerE_split (-r) hr', neg_sq]
  congr 1
  congr 1
  funext n
  rw [Odd.neg_pow ⟨n, rfl⟩]
  ring

/-- E(r²) ∏(1 + r^{2n+2}) = E(r⁴). -/
theorem eulerE_sq_mul (r : ℂ) (hr : ‖r‖ < 1) :
    eulerE (r ^ 2) * (∏' n : ℕ, (1 + r ^ (2 * n + 2))) = eulerE (r ^ 4) := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have h1 := multipliable_one_sub_pow (r ^ 2) hr2
  have h2 : Multipliable (fun n : ℕ => 1 + r ^ (2 * n + 2)) := by
    refine (multipliable_one_add_geom 1 (r ^ 2) hr2 1).congr (fun n => ?_)
    rw [one_mul, ← pow_mul]; ring_nf
  unfold eulerE
  rw [← h1.tprod_mul h2]
  congr 1
  funext n
  rw [← pow_mul, ← pow_mul]
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, show 4 * (n + 1) = 2 * (n + 1) + 2 * (n + 1) by ring,
    pow_add]
  ring

/-! ### The nome and Mathlib's eta -/

/-- q = e^{πiτ}. -/
def jq (τ : ℂ) : ℂ := cexp (π * I * τ)

theorem norm_jq (τ : ℂ) : ‖jq τ‖ = Real.exp (-π * τ.im) := by
  unfold jq; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem norm_jq_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖jq τ‖ < 1 := by
  rw [norm_jq, Real.exp_lt_one_iff]
  have := Real.pi_pos; nlinarith

theorem jq_pow (τ : ℂ) (k : ℕ) : jq τ ^ k = cexp (π * I * τ * k) := by
  unfold jq; rw [← Complex.exp_nat_mul]; congr 1; ring

theorem eta_eq_eulerE (w : ℂ) :
    ModularForm.eta w = cexp (2 * π * I * w / 24) * eulerE (cexp (2 * π * I * w)) := by
  unfold ModularForm.eta eulerE
  rw [Function.Periodic.qParam]
  congr 1
  congr 1
  funext n
  rw [ModularForm.eta_q_eq_pow]

theorem jtpX_eq (τ : ℂ) : jtpX τ = jq τ ^ 2 := by
  rw [jq_pow, jtpX]; congr 1; push_cast; ring

theorem jtpEuler_eq (τ : ℂ) : jtpEuler τ = eulerE (jq τ ^ 2) := by
  unfold jtpEuler eulerE; rw [jtpX_eq]

theorem eta_tau (τ : ℂ) :
    ModularForm.eta τ = cexp (2 * π * I * τ / 24) * eulerE (jq τ ^ 2) := by
  rw [eta_eq_eulerE, ← jtpX_eq, jtpX]

theorem eta_half (τ : ℂ) :
    ModularForm.eta (τ / 2) = cexp (2 * π * I * (τ / 2) / 24) * eulerE (jq τ) := by
  rw [eta_eq_eulerE]; congr 2; unfold jq; congr 1; ring

theorem eta_double (τ : ℂ) :
    ModularForm.eta (2 * τ) = cexp (2 * π * I * (2 * τ) / 24) * eulerE (jq τ ^ 4) := by
  rw [eta_eq_eulerE]; congr 2; rw [jq_pow]; congr 1; push_cast; ring

theorem eta_half_shift (τ : ℂ) :
    ModularForm.eta ((τ + 1) / 2) =
      cexp (2 * π * I * ((τ + 1) / 2) / 24) * eulerE (-jq τ) := by
  rw [eta_eq_eulerE]
  congr 2
  unfold jq
  have : 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I := by ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-! ### The three theta constants from the triple product -/

theorem jtpFactor_zero (τ : ℂ) (m : ℕ) :
    jtpFactor 0 τ m = (1 + jq τ ^ (2 * m + 1)) * (1 + jq τ ^ (2 * m + 1)) := by
  unfold jtpFactor
  rw [jq_pow]
  push_cast
  simp only [mul_zero, add_zero, sub_zero]

theorem jtpFactor_half (τ : ℂ) (m : ℕ) :
    jtpFactor (1 / 2) τ m = (1 - jq τ ^ (2 * m + 1)) * (1 - jq τ ^ (2 * m + 1)) := by
  unfold jtpFactor
  rw [jq_pow]
  have h1 : π * I * τ * (2 * (m : ℂ) + 1) + 2 * π * I * (1 / 2) =
      π * I * τ * ((2 * m + 1 : ℕ) : ℂ) + π * I := by push_cast; ring
  have h2 : π * I * τ * (2 * (m : ℂ) + 1) - 2 * π * I * (1 / 2) =
      π * I * τ * ((2 * m + 1 : ℕ) : ℂ) - π * I := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

theorem jtpFactor_tau_half (τ : ℂ) (m : ℕ) :
    jtpFactor (τ / 2) τ m = (1 + jq τ ^ (2 * m + 2)) * (1 + jq τ ^ (2 * m)) := by
  unfold jtpFactor
  rw [jq_pow, jq_pow]
  congr 2
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- θ(0,τ) = E(q²) (∏(1+q^{2m+1}))². -/
theorem theta_zero_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ 0 τ =
      eulerE (jq τ ^ 2) * ((∏' m : ℕ, (1 + jq τ ^ (2 * m + 1))) *
        ∏' m : ℕ, (1 + jq τ ^ (2 * m + 1))) := by
  have hq := norm_jq_lt_one hτ
  have hq2 : ‖jq τ ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (jq τ)]
  have hm : Multipliable (fun m : ℕ => 1 + jq τ ^ (2 * m + 1)) := by
    refine (multipliable_one_add_geom (jq τ) (jq τ ^ 2) hq2 0).congr (fun n => ?_)
    rw [add_zero, ← pow_mul, pow_succ]; ring
  rw [jacobi_triple_product 0 hτ, jtpEuler_eq, ← hm.tprod_mul hm]
  congr 1
  congr 1
  funext m
  exact jtpFactor_zero τ m

/-- θ(1/2,τ) = E(q²) (∏(1-q^{2m+1}))². -/
theorem theta_half_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 2) τ =
      eulerE (jq τ ^ 2) * ((∏' m : ℕ, (1 - jq τ ^ (2 * m + 1))) *
        ∏' m : ℕ, (1 - jq τ ^ (2 * m + 1))) := by
  have hq := norm_jq_lt_one hτ
  have hq2 : ‖jq τ ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (jq τ)]
  have hm : Multipliable (fun m : ℕ => 1 - jq τ ^ (2 * m + 1)) := by
    refine (multipliable_one_add_geom (-jq τ) (jq τ ^ 2) hq2 0).congr (fun n => ?_)
    rw [add_zero, ← pow_mul, pow_succ]; ring
  rw [jacobi_triple_product (1 / 2) hτ, jtpEuler_eq, ← hm.tprod_mul hm]
  congr 1
  congr 1
  funext m
  exact jtpFactor_half τ m

/-- θ(τ/2,τ) = 2 E(q²) (∏(1+q^{2m+2}))². -/
theorem theta_tau_half_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (τ / 2) τ =
      2 * eulerE (jq τ ^ 2) * ((∏' m : ℕ, (1 + jq τ ^ (2 * m + 2))) *
        ∏' m : ℕ, (1 + jq τ ^ (2 * m + 2))) := by
  have hq := norm_jq_lt_one hτ
  have hq2 : ‖jq τ ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (jq τ)]
  have hA : Multipliable (fun m : ℕ => 1 + jq τ ^ (2 * m + 2)) := by
    refine (multipliable_one_add_geom 1 (jq τ ^ 2) hq2 1).congr (fun n => ?_)
    rw [one_mul, ← pow_mul]; ring_nf
  have hB : Multipliable (fun m : ℕ => 1 + jq τ ^ (2 * m)) := by
    refine (multipliable_one_add_geom 1 (jq τ ^ 2) hq2 0).congr (fun n => ?_)
    rw [one_mul, add_zero, ← pow_mul]
  have hBshift : (∏' m : ℕ, (1 + jq τ ^ (2 * m))) =
      2 * ∏' m : ℕ, (1 + jq τ ^ (2 * m + 2)) := by
    have hB1 : Multipliable (fun m : ℕ => 1 + jq τ ^ (2 * (m + 1))) :=
      hA.congr (fun m => by rw [show 2 * m + 2 = 2 * (m + 1) by ring])
    rw [tprod_eq_zero_mul' (f := fun m : ℕ => 1 + jq τ ^ (2 * m)) hB1]
    have h0 : (1 : ℂ) + jq τ ^ (2 * 0) = 2 := by norm_num
    rw [h0]
    congr 2
  rw [jacobi_triple_product (τ / 2) hτ, jtpEuler_eq]
  have hfac : (fun m => jtpFactor (τ / 2) τ m) =
      (fun m => (1 + jq τ ^ (2 * m + 2)) * (1 + jq τ ^ (2 * m))) := by
    funext m; exact jtpFactor_tau_half τ m
  rw [hfac, hA.tprod_mul hB, hBshift]
  ring

/-! ### The theta-null / eta identities -/

/-- ϑ₀₁: θ(1/2,τ) η(τ) = η(τ/2)². -/
theorem theta01_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 2) τ * ModularForm.eta τ = ModularForm.eta (τ / 2) ^ 2 := by
  have hq := norm_jq_lt_one hτ
  rw [theta_half_eq hτ, eta_tau, eta_half, eulerE_split (jq τ) hq]
  have he : cexp (2 * π * I * (τ / 2) / 24) ^ 2 = cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, he]
  ring

/-- ϑ₁₀: e^{πiτ/4} θ(τ/2,τ) η(τ) = 2 η(2τ)². -/
theorem theta10_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ * ModularForm.eta τ =
      2 * ModularForm.eta (2 * τ) ^ 2 := by
  have hq := norm_jq_lt_one hτ
  rw [theta_tau_half_eq hτ, eta_tau, eta_double, ← eulerE_sq_mul (jq τ) hq]
  have he : cexp (2 * π * I * (2 * τ) / 24) ^ 2 =
      cexp (π * I * τ / 4) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow, he]
  ring

/-- ϑ₀₀: e^{πi/12} θ(0,τ) η(τ) = η((τ+1)/2)². -/
theorem theta00_mul_eta {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (π * I / 12) * jacobiTheta₂ 0 τ * ModularForm.eta τ =
      ModularForm.eta ((τ + 1) / 2) ^ 2 := by
  have hq := norm_jq_lt_one hτ
  rw [theta_zero_eq hτ, eta_tau, eta_half_shift, eulerE_neg_split (jq τ) hq]
  have he : cexp (2 * π * I * ((τ + 1) / 2) / 24) ^ 2 =
      cexp (π * I / 12) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow, he]
  ring

/-! ### Norm forms used for the genus-one Deligne constant -/

theorem norm_theta01 {τ : ℂ} (hτ : 0 < τ.im) :
    ‖jacobiTheta₂ (1 / 2) τ‖ * ‖ModularForm.eta τ‖ = ‖ModularForm.eta (τ / 2)‖ ^ 2 := by
  rw [← norm_mul, theta01_mul_eta hτ, norm_pow]

theorem norm_theta10 {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ‖ * ‖ModularForm.eta τ‖ =
      2 * ‖ModularForm.eta (2 * τ)‖ ^ 2 := by
  rw [← norm_mul, theta10_mul_eta hτ, norm_mul, norm_pow]
  norm_num

theorem norm_theta00 {τ : ℂ} (hτ : 0 < τ.im) :
    ‖jacobiTheta₂ 0 τ‖ * ‖ModularForm.eta τ‖ = ‖ModularForm.eta ((τ + 1) / 2)‖ ^ 2 := by
  have h := congrArg norm (theta00_mul_eta hτ)
  rw [norm_mul, norm_mul, norm_pow] at h
  have hu : ‖cexp (π * I / 12)‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.div_re]
  rw [hu, one_mul] at h
  exact h

end ArithCoh.Faltings.Elliptic.JacobiPort
