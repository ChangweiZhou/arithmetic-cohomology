module

public import Mathlib

/-!
# The projective-line calibration (V.09) and the absence of a bulk lower term (V.10)

For `X = ℙ¹_ℤ`, `L = O(1)` with the Fubini–Study metric rescaled by `e^{-a}`, the manuscript
derives the exact formula (equation `eq:P1-theta`)
`h¹_θ(n L̄_a) = ∑_{j=0}^n log ϑ(e^{2na} (n+1) C(n,j))`, `ϑ(b) = ∑_{m∈ℤ} e^{-π b m²}`.
We take this explicit formula as the definition `p1ThetaH1` and prove the three regimes of V.09:
for `a ≥ 0` (covering both `a > 0` and `a = 0`), `h¹_θ(n L̄_a) ∼ 4 exp(-π (n+1) e^{2na})`, and for
every `a` (in particular `a < 0`), `h¹_θ(n L̄_a) ≥ -2na - log(n+1)`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology Finset

namespace ArithCoh

/-- The rank-one theta function `ϑ(b) = ∑_{m ∈ ℤ} e^{-π b m²}`. -/
def varthetaZ (b : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-π * b * (m : ℝ) ^ 2)

/-- The explicit value `∑_{j=0}^n log ϑ(e^{2na} (n+1) C(n,j))` of `h¹_θ(n L̄_a)` on `ℙ¹_ℤ`
(equation `eq:P1-theta` of the manuscript). -/
def p1ThetaH1 (n : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1),
    Real.log (varthetaZ (Real.exp (2 * n * a) * ((n : ℝ) + 1) * (n.choose j : ℝ)))

lemma exp_neg_pi_mul_lt_one {b : ℝ} (hb : 0 < b) : Real.exp (-π * b) < 1 :=
  by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

lemma summable_nat_gauss {b : ℝ} (hb : 0 < b) :
    Summable fun k : ℕ => Real.exp (-π * b * (k : ℝ) ^ 2) := by
  refine (summable_geometric_of_lt_one (Real.exp_pos (-π * b)).le
    (exp_neg_pi_mul_lt_one hb)).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  have : 0 < π * b := by positivity
  nlinarith

lemma summable_int_gauss {b : ℝ} (hb : 0 < b) :
    Summable fun m : ℤ => Real.exp (-π * b * (m : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_nat_gauss hb
  · simpa using summable_nat_gauss hb

/-- `ϑ(b) = 1 + 2 ∑_{k ≥ 0} e^{-π b (k+1)²}`. -/
lemma varthetaZ_eq {b : ℝ} (hb : 0 < b) :
    varthetaZ b = 1 + 2 * ∑' k : ℕ, Real.exp (-π * b * ((k : ℝ) + 1) ^ 2) := by
  rw [varthetaZ, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun m => by simp)
    (summable_int_gauss hb)]
  have := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => Real.exp (-π * b * (k : ℝ) ^ 2))
  simp only [Int.cast_natCast] at this ⊢
  rw [this]
  simp

/-- Geometric majorant: `e^{-π b (k+1)²} ≤ q (q²)^k` with `q = e^{-π b}`. -/
lemma gauss_succ_le_geom {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.exp (-π * b * ((k : ℝ) + 1) ^ 2) ≤
      Real.exp (-π * b) * (Real.exp (-π * b) ^ 2) ^ k := by
  rw [← pow_mul, ← pow_succ', ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hk : (0 : ℝ) ≤ k := by positivity
  have : 0 < π * b := by positivity
  push_cast
  nlinarith [mul_nonneg this.le (sq_nonneg (k : ℝ))]

/-- Two-sided bounds on `ϑ(b) - 1` with `q = e^{-π b}`: `2q ≤ ϑ(b) - 1 ≤ 2q/(1-q²)`. -/
lemma varthetaZ_bounds {b : ℝ} (hb : 0 < b) :
    1 + 2 * Real.exp (-π * b) ≤ varthetaZ b ∧
      varthetaZ b ≤ 1 + 2 * (Real.exp (-π * b) / (1 - Real.exp (-π * b) ^ 2)) := by
  set q := Real.exp (-π * b) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := exp_neg_pi_mul_lt_one hb
  have hq21 : q ^ 2 < 1 := by nlinarith
  have hgeo : Summable fun k : ℕ => q * (q ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hq21).mul_left q
  have hS : Summable fun k : ℕ => Real.exp (-π * b * ((k : ℝ) + 1) ^ 2) :=
    hgeo.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (gauss_succ_le_geom hb)
  rw [varthetaZ_eq hb]
  constructor
  · have := hS.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at this
    linarith
  · have h1 := hS.tsum_le_tsum (gauss_succ_le_geom hb) hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq21] at h1
    rw [div_eq_mul_inv]
    linarith

lemma one_le_varthetaZ {b : ℝ} (hb : 0 < b) : 1 ≤ varthetaZ b := by
  have := (varthetaZ_bounds hb).1
  linarith [Real.exp_pos (-π * b)]

lemma exp_neg_pi_lt_half : Real.exp (-π) < 1 / 2 := by
  have h1 : Real.exp (-π) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [Real.pi_gt_three])
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  linarith

/-- For `b ≥ 1`: `|log ϑ(b) - 2 e^{-π b}| ≤ 4 e^{-2π b}`, in the form of two inequalities. -/
lemma log_varthetaZ_bounds {b : ℝ} (hb : 1 ≤ b) :
    2 * Real.exp (-π * b) - 4 * Real.exp (-π * b) ^ 2 ≤ Real.log (varthetaZ b) ∧
      Real.log (varthetaZ b) ≤ 2 * Real.exp (-π * b) + 4 * Real.exp (-π * b) ^ 2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hlo, hhi⟩ := varthetaZ_bounds hb0
  set q := Real.exp (-π * b) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqh : q < 1 / 2 := by
    have : q ≤ Real.exp (-π) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith [exp_neg_pi_lt_half]
  have hθpos : 0 < varthetaZ b := by linarith
  constructor
  · have h1 := Real.log_le_log (by positivity) hlo
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * q by positivity)
    have h3 : 2 * q - 4 * q ^ 2 ≤ 1 - (1 + 2 * q)⁻¹ := by
      rw [show 1 - (1 + 2 * q)⁻¹ = 2 * q / (1 + 2 * q) by field_simp; ring,
        le_div_iff₀ (by positivity)]
      nlinarith [pow_pos hq0 3]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hθpos
    have h3 : q / (1 - q ^ 2) ≤ q + 2 * q ^ 2 := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith [pow_pos hq0 3, pow_pos hq0 4]
    linarith

/-- One-dimensional Poisson summation gives `ϑ(b) ≥ b^{-1/2}`. -/
lemma rpow_neg_half_le_varthetaZ {b : ℝ} (hb : 0 < b) : 1 / b ^ (1 / 2 : ℝ) ≤ varthetaZ b := by
  have hP := Real.tsum_exp_neg_mul_int_sq hb
  have h1 : 1 ≤ ∑' n : ℤ, Real.exp (-π / b * (n : ℝ) ^ 2) := by
    have := one_le_varthetaZ (inv_pos.2 hb)
    rw [varthetaZ] at this
    convert this using 3
  rw [varthetaZ, hP]
  have : 0 < 1 / b ^ (1 / 2 : ℝ) := by positivity
  nlinarith

/-- For `1 ≤ i + 1 ≤ m`, `C(m+1, i+1) ≥ 2`. -/
lemma two_le_choose_succ {m i : ℕ} (hi : i < m) : 2 ≤ (m + 1).choose (i + 1) := by
  rw [Nat.choose_succ_succ]
  have h1 : 0 < m.choose i := Nat.choose_pos hi.le
  have h2 : 0 < m.choose (Nat.succ i) := Nat.choose_pos hi
  omega

/-- Splitting off the endpoint indices `j = 0` and `j = n` of the sum over `0 ≤ j ≤ n`. -/
lemma sum_range_endpoints (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 2), f j = f 0 + f (m + 1) + ∑ i ∈ range m, f (i + 1) := by
  rw [sum_range_succ, sum_range_succ']
  ring

/-- **V.09, the regime `a < 0` (in fact valid for every `a`).**
`h¹_θ(n L̄_a) ≥ -2na - log(n+1)`. -/
theorem p1ThetaH1_ge (n : ℕ) (a : ℝ) : -2 * n * a - Real.log (n + 1) ≤ p1ThetaH1 n a := by
  have hterm : ∀ j, 0 ≤ Real.log
      (varthetaZ (Real.exp (2 * n * a) * ((n : ℝ) + 1) * (n.choose j : ℝ))) ∨ n.choose j = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos (n.choose j) with h | h
    · exact Or.inr h
    · left
      apply Real.log_nonneg
      apply one_le_varthetaZ
      have : (0 : ℝ) < n.choose j := by exact_mod_cast h
      positivity
  set B := Real.exp (2 * n * a) * ((n : ℝ) + 1) with hB
  have hB0 : 0 < B := by positivity
  have hlogB : Real.log B = 2 * n * a + Real.log (n + 1) := by
    rw [hB, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hend : -(1 / 2) * Real.log B ≤ Real.log (varthetaZ B) := by
    have h := rpow_neg_half_le_varthetaZ hB0
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
      Real.log_rpow hB0] at h'
    linarith
  have hmid : ∀ j, 0 ≤ Real.log (varthetaZ (B * (n.choose j : ℝ))) ∨ n.choose j = 0 := hterm
  rcases n with _ | m
  · simp [p1ThetaH1, hB] at hend ⊢
    exact Real.log_nonneg (one_le_varthetaZ one_pos)
  · rw [p1ThetaH1, sum_range_endpoints]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
    rw [← hB]
    have hsum : 0 ≤ ∑ i ∈ range m, Real.log (varthetaZ (B * ((m + 1).choose (i + 1) : ℝ))) := by
      refine sum_nonneg fun i hi => ?_
      rcases hmid (i + 1) with h | h
      · exact h
      · exact absurd h (Nat.choose_pos (by simp at hi; omega)).ne'
    push_cast at hlogB ⊢
    linarith

/-- Bound on the non-endpoint terms: for `x ≥ 1`, `0 ≤ log ϑ(x) ≤ 6 e^{-π x}`. -/
lemma log_varthetaZ_le_six {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log (varthetaZ x) ∧ Real.log (varthetaZ x) ≤ 6 * Real.exp (-π * x) := by
  refine ⟨Real.log_nonneg (one_le_varthetaZ (by linarith)), ?_⟩
  have h := (log_varthetaZ_bounds hx).2
  have hq1 : Real.exp (-π * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hq0 := Real.exp_pos (-π * x)
  nlinarith

/-- **V.09, the regimes `a > 0` and `a = 0`.** For `a ≥ 0`,
`h¹_θ(n L̄_a) ∼ 4 exp(-π (n+1) e^{2na})` as `n → ∞`. -/
theorem p1ThetaH1_asymp {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => p1ThetaH1 n a /
      (4 * Real.exp (-π * (Real.exp (2 * n * a) * ((n : ℝ) + 1))))) atTop (𝓝 1) := by
  set g : ℕ → ℝ := fun n => 2 * ((n : ℝ) + 1) * Real.exp (-π * ((n : ℝ) + 1)) with hg
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds |>.const_mul_atTop
        Real.pi_pos : Tendsto (fun n : ℕ => π * ((n : ℝ) + 1)) atTop atTop)
    have h2 := h.const_mul (2 / π)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, pow_one, hg]
    field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg0
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set B := Real.exp (2 * ((m + 1 : ℕ) : ℝ) * a) * (((m + 1 : ℕ) : ℝ) + 1) with hB
  have hB1 : ((m + 1 : ℕ) : ℝ) + 1 ≤ B := by
    rw [hB]
    have : 1 ≤ Real.exp (2 * ((m + 1 : ℕ) : ℝ) * a) := Real.one_le_exp (by positivity)
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    nlinarith
  have hB2 : 1 ≤ B := by
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  set q := Real.exp (-π * B) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqg : q ≤ Real.exp (-π * (((m + 1 : ℕ) : ℝ) + 1)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  -- the endpoint terms
  obtain ⟨hlo, hhi⟩ := log_varthetaZ_bounds hB2
  rw [← hq] at hlo hhi
  -- the middle terms
  set M := ∑ i ∈ range m, Real.log (varthetaZ (B * ((m + 1).choose (i + 1) : ℝ))) with hM
  have hM0 : 0 ≤ M := sum_nonneg fun i hi => by
    have h2 : (2 : ℝ) ≤ (m + 1).choose (i + 1) := by
      exact_mod_cast two_le_choose_succ (by simpa using hi)
    exact (log_varthetaZ_le_six (by nlinarith)).1
  have hM1 : M ≤ m * (6 * q ^ 2) := by
    have : M ≤ ∑ _i ∈ range m, 6 * q ^ 2 := sum_le_sum fun i hi => by
      have h2 : (2 : ℝ) ≤ (m + 1).choose (i + 1) := by
        exact_mod_cast two_le_choose_succ (by simpa using hi)
      refine (log_varthetaZ_le_six (by nlinarith)).2.trans ?_
      rw [hq, ← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.2
      push_cast
      have : 0 ≤ π * B := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 this]
    simpa using this
  have hp : p1ThetaH1 (m + 1) a = 2 * Real.log (varthetaZ B) + M := by
    rw [p1ThetaH1, sum_range_endpoints]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
    rw [← hB, hM]
    ring
  rw [hp, Real.norm_eq_abs]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have habs : |2 * Real.log (varthetaZ B) + M - 4 * q| ≤ (8 + 6 * m) * q ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hkey : |(2 * Real.log (varthetaZ B) + M) / (4 * q) - 1| ≤ (2 + 3 / 2 * m) * q := by
    rw [show (2 * Real.log (varthetaZ B) + M) / (4 * q) - 1 =
      (2 * Real.log (varthetaZ B) + M - 4 * q) / (4 * q) by field_simp,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * q), div_le_iff₀ (by positivity)]
    nlinarith
  refine hkey.trans ?_
  simp only [hg]
  push_cast at hqg ⊢
  have : (2 + 3 / 2 * (m : ℝ)) ≤ 2 * ((m : ℝ) + 1 + 1) := by linarith
  calc (2 + 3 / 2 * (m : ℝ)) * q ≤ 2 * ((m : ℝ) + 1 + 1) * q :=
        mul_le_mul_of_nonneg_right this hq0.le
    _ ≤ 2 * ((m : ℝ) + 1 + 1) * Real.exp (-π * ((m : ℝ) + 1 + 1)) :=
        mul_le_mul_of_nonneg_left hqg (by positivity)

/-- **V.10 (no bulk lower correction).** If a nonnegative sequence (such as `h¹_θ(B L^n)` under
V.04) satisfies `a_n ≤ exp(-e^{κ n})` for all large `n`, with `κ > 0`, then `n^k a_n → 0` for every
fixed `k`. -/
theorem tendsto_pow_mul_of_double_exp {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ n in atTop, u n ≤ Real.exp (-Real.exp (κ * n))) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * u n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (κ ^ k)⁻¹ * ((κ * n) ^ k * Real.exp (-(κ * n)))) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hκ)).const_mul (κ ^ k)⁻¹
    rw [mul_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun n => by have := hu n; positivity) ?_ h0
  filter_upwards [h] with n hn
  have hk : (0 : ℝ) < κ ^ k := pow_pos hκ k
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hn.trans (Real.exp_le_exp.2 ?_)
  have := Real.add_one_le_exp (κ * n)
  linarith

/-- **V.10 (in particular).** Under the same hypothesis, no strictly positive lower bound
independent of `n` holds for all large `n`. -/
theorem not_eventually_pos_lower_of_double_exp {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) {κ : ℝ}
    (hκ : 0 < κ) (h : ∀ᶠ n in atTop, u n ≤ Real.exp (-Real.exp (κ * n))) :
    ¬ ∃ c > 0, ∀ᶠ n in atTop, c ≤ u n := by
  rintro ⟨c, hc, hcu⟩
  have ht := tendsto_pow_mul_of_double_exp hu hκ h 0
  simp only [pow_zero, one_mul] at ht
  have := (ht.eventually (gt_mem_nhds hc)).and hcu
  obtain ⟨n, hn1, hn2⟩ := this.exists
  linarith

end ArithCoh
