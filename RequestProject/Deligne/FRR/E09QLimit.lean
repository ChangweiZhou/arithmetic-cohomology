import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! # E09 step (1), part 2: the first `q`-coefficient of `E₄³ − E₆²` (worker wF1)

* `frr_sigmaSeries_div_q_tendsto`: `q⁻¹ Σ_{n≥1} σ_j(n) qⁿ → 1` as `Im τ → ∞` (Tannery).
* `frr_E4_eq`, `frr_E6_eq`: `E₄ = 1 + 240 Σ σ₃(n)qⁿ`, `E₆ = 1 − 504 Σ σ₅(n)qⁿ`.
* `frr_E4cube_sub_E6sq_div_q_tendsto`: `(E₄³ − E₆²)/q → 1728`.
-/

set_option autoImplicit false
noncomputable section
open Complex ModularForm EisensteinSeries Filter Topology ArithmeticFunction
open UpperHalfPlane hiding I
open scoped Real

namespace ArithCoh.Deligne.FRR

/-- `σ_j(n) ≤ n^(j+1)`. -/
theorem frr_sigma_le_pow (j n : ℕ) : (sigma j n : ℝ) ≤ (n : ℝ) ^ (j + 1) := by
  have h : sigma j n ≤ n ^ (j + 1) := by
    rw [sigma_apply, pow_succ]
    calc ∑ d ∈ n.divisors, d ^ j ≤ ∑ _d ∈ n.divisors, n ^ j :=
          Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) j
      _ = n.divisors.card * n ^ j := by simp
      _ ≤ n * n ^ j := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
      _ = n ^ j * n := by ring
  exact_mod_cast h

theorem frr_norm_q_le (τ : ℍ) (hτ : 1 ≤ τ.im) :
    ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-2 * π) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (2 * π * I * (τ : ℂ)).re = -2 * π * τ.im := by simp
  rw [this]
  nlinarith [Real.pi_pos]

/-- `q⁻¹ ∑_{n ≥ 1} σ_j(n) qⁿ → 1` as `Im τ → ∞`. -/
theorem frr_sigmaSeries_div_q_tendsto (j : ℕ) :
    Tendsto (fun τ : ℍ => (∑' n : ℕ+, (sigma j n : ℂ) * cexp (2 * π * I * τ) ^ (n : ℤ)) /
      cexp (2 * π * I * τ)) atImInfty (𝓝 1) := by
  set r : ℝ := Real.exp (-2 * π) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hq : Tendsto (fun τ : ℍ => cexp (2 * π * I * τ)) atImInfty (𝓝 0) := by
    have := qParam_tendsto_atImInfty (h := 1) one_pos
    refine this.congr fun τ => ?_
    simp [Function.Periodic.qParam]
  let f : ℍ → ℕ+ → ℂ := fun τ n => (sigma j n : ℂ) * cexp (2 * π * I * τ) ^ ((n : ℕ) - 1)
  let g : ℕ+ → ℂ := fun n => if (n : ℕ) = 1 then 1 else 0
  let boundN : ℕ → ℝ := fun n => (n : ℝ) ^ (j + 1) * r ^ (n - 1)
  let bound : ℕ+ → ℝ := fun n => boundN n
  have hrpos : 0 < r := Real.exp_pos _
  have hsum : Summable bound := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (j + 1)
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
    have h2 := ((summable_nat_add_iff 1).mpr h1).div_const r
    refine (summable_pnat_iff_summable_succ (f := boundN)).mpr (h2.congr fun m => ?_)
    simp only [boundN, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hlim : ∀ n : ℕ+, Tendsto (f · n) atImInfty (𝓝 (g n)) := by
    intro n
    by_cases hn : (n : ℕ) = 1
    · simp only [f, g, hn, if_true, Nat.sub_self, pow_zero, mul_one]
      have : sigma j 1 = 1 := by simp
      simp [this]
    · simp only [f, g, hn, if_false]
      have hpos : 0 < (n : ℕ) - 1 := by have := n.pos; omega
      have := (hq.pow ((n : ℕ) - 1)).const_mul (sigma j n : ℂ)
      rwa [zero_pow hpos.ne', mul_zero] at this
  have hbd : ∀ᶠ τ in atImInfty, ∀ n : ℕ+, ‖f τ n‖ ≤ bound n := by
    refine (atImInfty_mem _).mpr ⟨1, fun τ hτ n => ?_⟩
    simp only [f, bound, boundN, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (frr_sigma_le_pow j n)
      (pow_le_pow_left₀ (norm_nonneg _) (frr_norm_q_le τ hτ) _) (by positivity) (by positivity)
  have ht := tendsto_tsum_of_dominated_convergence hsum hlim hbd
  have hg : ∑' n, g n = 1 := by
    rw [tsum_eq_single 1 (fun n hn => by simp [g, PNat.coe_eq_one_iff, hn])]
    simp [g]
  rw [hg] at ht
  refine ht.congr fun τ => ?_
  have hq0 : cexp (2 * π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  rw [eq_div_iff hq0, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  simp only [f, mul_assoc]
  congr 1
  rw [← pow_succ, zpow_natCast]
  congr 1
  have := n.pos; omega

theorem frr_E4_eq (τ : ℍ) :
    E (k := 4) (by norm_num) τ =
      1 + 240 * ∑' n : ℕ+, (sigma 3 n : ℂ) * cexp (2 * π * I * τ) ^ (n : ℤ) := by
  rw [q_expansion_bernoulli (k := 4) (by norm_num) (by decide) τ,
    bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  push_cast
  ring

theorem frr_E6_eq (τ : ℍ) :
    E (k := 6) (by norm_num) τ =
      1 - 504 * ∑' n : ℕ+, (sigma 5 n : ℂ) * cexp (2 * π * I * τ) ^ (n : ℤ) := by
  have h6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
    simp [Finset.sum_range_succ, bernoulli'_four, bernoulli'_three, bernoulli'_two,
      bernoulli'_one, bernoulli'_zero, Nat.choose]
    rw [bernoulli'_eq_zero_of_odd (by decide) (by norm_num)]; norm_num
  rw [q_expansion_bernoulli (k := 6) (by norm_num) (by decide) τ, h6]
  push_cast
  ring

/-- `(E₄³ − E₆²)/q → 1728` as `Im τ → ∞`. -/
theorem frr_E4cube_sub_E6sq_div_q_tendsto :
    Tendsto (fun τ : ℍ => (E (k := 4) (by norm_num) τ ^ 3 - E (k := 6) (by norm_num) τ ^ 2) /
      cexp (2 * π * I * τ)) atImInfty (𝓝 1728) := by
  have hq : Tendsto (fun τ : ℍ => cexp (2 * π * I * τ)) atImInfty (𝓝 0) := by
    have := qParam_tendsto_atImInfty (h := 1) one_pos
    refine this.congr fun τ => ?_
    simp [Function.Periodic.qParam]
  have ha := frr_sigmaSeries_div_q_tendsto 3
  have hb := frr_sigmaSeries_div_q_tendsto 5
  have hlim := ((ha.const_mul 720).add (hb.const_mul 1008)).add
    (hq.mul ((((ha.pow 2).const_mul (3 * 240 ^ 2)).add
      ((hq.mul (ha.pow 3)).const_mul (240 ^ 3))).sub ((hb.pow 2).const_mul (504 ^ 2))))
  have h1728 : (720 * 1 + 1008 * 1 + 0 * (3 * 240 ^ 2 * 1 ^ 2 + 240 ^ 3 * (0 * 1 ^ 3) -
      504 ^ 2 * 1 ^ 2) : ℂ) = 1728 := by norm_num
  rw [h1728] at hlim
  refine hlim.congr fun τ => ?_
  have hq0 : cexp (2 * π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  rw [frr_E4_eq, frr_E6_eq]
  field_simp
  ring

end ArithCoh.Deligne.FRR
