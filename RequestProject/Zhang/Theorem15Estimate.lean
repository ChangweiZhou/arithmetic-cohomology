import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Zhang (1992), §5 and Lemma 1.6: the exponential estimates

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992). The proof of Theorem 1.5 (§5) and of Lemma 1.6 end with real
estimates which we prove here:

* `combine_subexponential` — the combination of the estimates (a), (b),
  (c) of §5 (Theorem 4.1: `h_{N'+1} ≤ C e^{N ε₁}` for every `ε₁ > 0`,
  Theorem 2.2: `λ(Γ(D_{N'+1}, L_{N'+1})) ≤ C e^{-N' c}`, Theorem 3.2:
  `ρ_{N'+1} ≤ C e^{N ε₂}` for every `ε₂ > 0`) into
  `λ(Γ_{N'+1}/Γ_{N'}) ≤ exp(-c₃ N' + c₄)`.
* `filtration_sum_le` and `eventually_lambda_lt_one` — the final
  summation of §5: from Lemma 5.1 and the bounds
  `ρ(Γ_{N'}) ≤ exp((N' - N) c₁ + c₂)`, one gets
  `λ(Γ_N) ≤ exp(-c₅ N + c₆) rank Γ_N`, and since `rank Γ_N` grows linearly
  (Riemann–Roch on the generic fibre), `λ(Γ_N) < 1` for `N ≫ 0`.
* `eventually_mul_exp_lt_one` — the analytic step in Lemma 1.6
  ((2) ⇒ (1)) and Theorem 2.2: a polynomially growing rank times an
  exponentially decaying `λ` is eventually `< 1`.

The inputs (Lemma 5.1, Theorems 2.2, 3.2, 4.1, Riemann–Roch) enter as
hypotheses.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Real

namespace ArithCoh.Zhang

/-- A polynomially bounded sequence times `exp(-c n)` is eventually `< 1`. -/
theorem eventually_mul_exp_lt_one (c : ℝ) (hc : 0 < c) (a b C : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (a * (n : ℝ) ^ d + b) * exp (-c * n) < 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ d * exp (-c * x)) atTop (nhds 0) := by
    have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) c hc
    refine this.congr fun x => ?_
    simp [Real.rpow_natCast]
  have h2 : Tendsto (fun x : ℝ => exp (-c * x)) atTop (nhds 0) := by
    have := (tendsto_exp_atBot).comp
      (tendsto_id.const_mul_atTop_of_neg (show -c < 0 by linarith))
    simpa [Function.comp_def] using this
  have h3 : Tendsto (fun x : ℝ => C * (a * (x ^ d * exp (-c * x)) + b * exp (-c * x)))
      atTop (nhds 0) := by
    simpa using (h1.const_mul a |>.add (h2.const_mul b)).const_mul C
  have h4 := (h3.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos)
  filter_upwards [h4] with n hn
  simp only [Function.comp_apply] at hn
  calc C * (a * (n : ℝ) ^ d + b) * exp (-c * n)
      = C * (a * ((n : ℝ) ^ d * exp (-c * n)) + b * exp (-c * n)) := by ring
    _ < 1 := hn

/-- **Zhang, Lemma 1.6, (2) ⇒ (1)** (analytic step). If
`λ(Γ(L^{⊗ n})) ≤ exp(-n ε)` and `rank Γ(L^{⊗ n}) ≤ a nᵈ + b` then
`μ(Γ(L^{⊗ n})) ≤ rank · λ < 1` for `n ≫ 0`. -/
theorem lemma_1_6_two_imp_one (lam mu rank : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (a b : ℝ) (d : ℕ)
    (hmu : ∀ n, mu n ≤ rank n * lam n) (hlam0 : ∀ n, 0 ≤ lam n)
    (hlam : ∀ᶠ n in atTop, lam n ≤ exp (-ε * n))
    (hrank : ∀ n, 0 ≤ rank n ∧ rank n ≤ a * (n : ℝ) ^ d + b) :
    ∀ᶠ n in atTop, mu n < 1 := by
  filter_upwards [hlam, eventually_mul_exp_lt_one ε hε a b 1 d] with n hn hn'
  calc mu n ≤ rank n * lam n := hmu n
    _ ≤ (a * (n : ℝ) ^ d + b) * exp (-ε * n) :=
        mul_le_mul (hrank n).2 hn (hlam0 n) (le_trans (hrank n).1 (hrank n).2)
    _ < 1 := by simpa using hn'

/-- **Zhang, §5, estimates (a), (b), (c) combined.** -/
theorem combine_subexponential (h ρ lD : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hh : ∀ ε > 0, ∃ C, ∀ N, 0 ≤ h N ∧ h N ≤ C * exp (ε * N))
    (hρ : ∀ ε > 0, ∃ C, ∀ N, 0 ≤ ρ N ∧ ρ N ≤ C * exp (ε * N))
    (hlD : ∃ C, ∀ N, 0 ≤ lD N ∧ lD N ≤ C * exp (-c * N)) :
    ∃ c₃ > 0, ∃ c₄, ∀ N, ρ N * h N * lD N ≤ exp (-c₃ * N + c₄) := by
  obtain ⟨C₁, hC₁⟩ := hh (c / 4) (by positivity)
  obtain ⟨C₂, hC₂⟩ := hρ (c / 4) (by positivity)
  obtain ⟨C₃, hC₃⟩ := hlD
  set C := max (C₁ * C₂ * C₃) 1 with hC
  refine ⟨c / 2, by positivity, log C, fun N => ?_⟩
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have e1 := hC₁ N; have e2 := hC₂ N; have e3 := hC₃ N
  have hC₁0 : 0 ≤ C₁ := by
    have := e1.2; have := exp_pos (c / 4 * N)
    by_contra hneg; push_neg at hneg; nlinarith [e1.1]
  have hC₂0 : 0 ≤ C₂ := by
    have := e2.2; have := exp_pos (c / 4 * N)
    by_contra hneg; push_neg at hneg; nlinarith [e2.1]
  calc ρ N * h N * lD N
      ≤ (C₂ * exp (c / 4 * N)) * (C₁ * exp (c / 4 * N)) * (C₃ * exp (-c * N)) := by
        gcongr
        · exact mul_nonneg e2.1 e1.1
        · exact e2.2
        · exact e1.2
        · exact e3.2
    _ = (C₁ * C₂ * C₃) * (exp (c / 4 * N) * exp (c / 4 * N) * exp (-c * N)) := by ring
    _ = (C₁ * C₂ * C₃) * exp (-(c / 2) * N) := by
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ C * exp (-(c / 2) * N) := by gcongr; exact le_max_left _ _
    _ = exp (-(c / 2) * N + log C) := by rw [exp_add, exp_log hCpos]; ring

/-- **Zhang, §5, the summation.** With Lemma 5.1 in the form
`λ(Γ_N) ≤ ∑_{N' < N} ρ(N', N) λ'(N') r(N')` and the bounds
`ρ(N', N) ≤ exp((N' - N) c₁ + c₂)`, `λ'(N') ≤ exp(-c₃ N' + c₄)`, one gets
`λ(Γ_N) ≤ exp(-min(c₁,c₃) N + c₂ + c₄) ∑ r(N')`. -/
theorem filtration_sum_le (lam : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) (lq r : ℕ → ℝ)
    (c₁ c₂ c₃ c₄ : ℝ) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (h51 : ∀ N, lam N ≤ ∑ k ∈ Finset.range N, ρ k N * lq k * r k)
    (hρ : ∀ k N, k < N → 0 ≤ ρ k N ∧ ρ k N ≤ exp (((k : ℝ) - N) * c₁ + c₂))
    (hlq : ∀ k, 0 ≤ lq k ∧ lq k ≤ exp (-c₃ * k + c₄))
    (hr : ∀ k, 0 ≤ r k) (N : ℕ) :
    lam N ≤ exp (-(min c₁ c₃) * N + (c₂ + c₄)) * ∑ k ∈ Finset.range N, r k := by
  refine (h51 N).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkN : k < N := Finset.mem_range.mp hk
  obtain ⟨hρ0, hρ1⟩ := hρ k N hkN
  obtain ⟨hl0, hl1⟩ := hlq k
  have hexp : exp (((k : ℝ) - N) * c₁ + c₂) * exp (-c₃ * k + c₄) ≤
      exp (-(min c₁ c₃) * N + (c₂ + c₄)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hm1 : min c₁ c₃ ≤ c₁ := min_le_left _ _
    have hm3 : min c₁ c₃ ≤ c₃ := min_le_right _ _
    nlinarith
  calc ρ k N * lq k * r k
      ≤ exp (((k : ℝ) - N) * c₁ + c₂) * exp (-c₃ * k + c₄) * r k := by
        gcongr
        · exact hr k
    _ ≤ exp (-(min c₁ c₃) * N + (c₂ + c₄)) * r k :=
        mul_le_mul_of_nonneg_right hexp (hr k)

/-- **Zhang, end of §5.** Since `rank Γ_N` is linear in `N`, the bound of
`filtration_sum_le` gives `λ(Γ_N) < 1` for `N ≫ 0`. -/
theorem eventually_lambda_lt_one (lam : ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) (lq r : ℕ → ℝ)
    (c₁ c₂ c₃ c₄ a b : ℝ) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃)
    (h51 : ∀ N, lam N ≤ ∑ k ∈ Finset.range N, ρ k N * lq k * r k)
    (hρ : ∀ k N, k < N → 0 ≤ ρ k N ∧ ρ k N ≤ exp (((k : ℝ) - N) * c₁ + c₂))
    (hlq : ∀ k, 0 ≤ lq k ∧ lq k ≤ exp (-c₃ * k + c₄))
    (hr : ∀ k, 0 ≤ r k)
    (hrank : ∀ N, ∑ k ∈ Finset.range N, r k ≤ a * N + b) :
    ∀ᶠ N in atTop, lam N < 1 := by
  have hc : 0 < min c₁ c₃ := lt_min hc₁ hc₃
  filter_upwards [eventually_mul_exp_lt_one (min c₁ c₃) hc a b (exp (c₂ + c₄)) 1]
    with N hN
  refine lt_of_le_of_lt (filtration_sum_le lam ρ lq r c₁ c₂ c₃ c₄ hc₁ hc₃ h51 hρ hlq hr N)
    (lt_of_le_of_lt ?_ hN)
  rw [pow_one, exp_add, add_comm (-(min c₁ c₃) * N), exp_add]
  have := hrank N
  have h0 : 0 ≤ exp (c₂ + c₄) * exp (-(min c₁ c₃) * N) := by positivity
  calc exp (c₂ + c₄) * exp (-(min c₁ c₃) * N) * ∑ k ∈ Finset.range N, r k
      ≤ exp (c₂ + c₄) * exp (-(min c₁ c₃) * N) * (a * N + b) :=
        mul_le_mul_of_nonneg_left this h0
    _ = exp (c₂ + c₄) * (a * N + b) * exp (-(min c₁ c₃) * N) := by ring

end ArithCoh.Zhang
