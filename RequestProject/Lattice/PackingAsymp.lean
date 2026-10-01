module

public import RequestProject.Lattice.Packing

/-!
# Double-exponential theta vanishing from an exponentially growing first minimum (V.03)
-/

@[expose] public section

noncomputable section

open Module Submodule Real Filter Topology Asymptotics

namespace ArithCoh

lemma two_mul_add_three_le_five_pow (n : ℕ) (hn : 1 ≤ n) : (2 * n + 3 : ℝ) ≤ 5 ^ (n ^ 2) := by
  have h1 : 2 * n + 3 ≤ 5 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have h2 : 5 ^ n ≤ 5 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow two_ne_zero n)
  exact_mod_cast h1.trans h2

/-- Explicit bound for the packing series once `π ℓ² ≥ 2 R log 5` and `e^{-πℓ²/2} ≤ 1/2`. -/
lemma packing_series_le {R : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hbig : 2 * R * Real.log 5 ≤ π * ℓ ^ 2)
    (hhalf : Real.exp (-(π * ℓ ^ 2 / 2)) ≤ 1 / 2) :
    ∑' j : ℕ, ((2 * (j + 1) + 3 : ℝ)) ^ R * Real.exp (-π * (j + 1) ^ 2 * ℓ ^ 2) ≤
      2 * Real.exp (-(π * ℓ ^ 2 / 2)) := by
  set r := Real.exp (-(π * ℓ ^ 2 / 2)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by linarith
  have hgeo : Summable fun j : ℕ => r ^ (j + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r |>.congr fun j => by ring
  have hterm : ∀ j : ℕ, ((2 * (j + 1) + 3 : ℝ)) ^ R * Real.exp (-π * (j + 1) ^ 2 * ℓ ^ 2) ≤
      r ^ (j + 1) := by
    intro j
    have h5 := two_mul_add_three_le_five_pow (j + 1) (by omega)
    push_cast at h5
    have hpow : ((2 * ((j : ℝ) + 1) + 3)) ^ R ≤ Real.exp (R * (((j : ℝ) + 1) ^ 2 * Real.log 5)) := by
      calc ((2 * ((j : ℝ) + 1) + 3)) ^ R ≤ ((5 : ℝ) ^ ((j + 1) ^ 2)) ^ R :=
            pow_le_pow_left₀ (by positivity) h5 R
        _ = Real.exp (R * (((j : ℝ) + 1) ^ 2 * Real.log 5)) := by
            rw [← pow_mul, show (5 : ℝ) = Real.exp (Real.log 5) by
              rw [Real.exp_log (by norm_num)], ← Real.exp_nat_mul, Real.log_exp]
            push_cast; ring
    have hrpow : r ^ (j + 1) = Real.exp (((j : ℝ) + 1) * (-(π * ℓ ^ 2 / 2))) := by
      rw [hr, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hrpow]
    calc ((2 * ((j : ℝ) + 1) + 3)) ^ R * Real.exp (-π * ((j : ℝ) + 1) ^ 2 * ℓ ^ 2)
        ≤ Real.exp (R * (((j : ℝ) + 1) ^ 2 * Real.log 5)) *
            Real.exp (-π * ((j : ℝ) + 1) ^ 2 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp (R * (((j : ℝ) + 1) ^ 2 * Real.log 5) - π * ((j : ℝ) + 1) ^ 2 * ℓ ^ 2) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (((j : ℝ) + 1) * (-(π * ℓ ^ 2 / 2))) := by
          apply Real.exp_le_exp.2
          have hj : ((j : ℝ) + 1) ≤ ((j : ℝ) + 1) ^ 2 := by
            nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
          have hsq : 0 ≤ ((j : ℝ) + 1) ^ 2 := by positivity
          have hpl : 0 ≤ π * ℓ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hbig hsq, mul_le_mul_of_nonneg_left hj hpl]
  calc _ ≤ ∑' j : ℕ, r ^ (j + 1) :=
        (summable_packing_series hℓ R).tsum_le_tsum hterm hgeo
    _ = r * (1 - r)⁻¹ := by
        rw [show (fun j : ℕ => r ^ (j + 1)) = fun j => r * r ^ j by ext j; ring, tsum_mul_left,
          tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ 2 * r := by
        rw [mul_comm 2 r]
        apply mul_le_mul_of_nonneg_left _ hr0
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

/-- Polynomials are eventually dominated by exponentials along `ℕ`. -/
lemma eventually_poly_le_exp (K : ℝ) (p : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, K * ((n : ℝ) + 1) ^ p ≤ Real.exp (b * n) := by
  have ho := (isLittleO_pow_exp_pos_mul_atTop p hb).bound
    (show (0 : ℝ) < 1 / (|K| * 2 ^ p + 1) by positivity)
  have ho' := tendsto_natCast_atTop_atTop.eventually ho
  filter_upwards [ho', eventually_ge_atTop 1] with n hn hn1
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _)] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have habs : |(n : ℝ)| = n := abs_of_nonneg (by positivity)
  rw [habs] at hn
  have h2 : ((n : ℝ) + 1) ^ p ≤ 2 ^ p * (n : ℝ) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have hK : K ≤ |K| := le_abs_self K
  have hpos : 0 < |K| * 2 ^ p + 1 := by positivity
  calc K * ((n : ℝ) + 1) ^ p ≤ |K| * (2 ^ p * (n : ℝ) ^ p) :=
        mul_le_mul hK h2 (by positivity) (abs_nonneg K)
    _ = (|K| * 2 ^ p) * (n : ℝ) ^ p := by ring
    _ ≤ (|K| * 2 ^ p + 1) * (n : ℝ) ^ p := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (|K| * 2 ^ p + 1) * (1 / (|K| * 2 ^ p + 1) * Real.exp (b * n)) :=
        mul_le_mul_of_nonneg_left hn hpos.le
    _ = Real.exp (b * n) := by field_simp

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- **V.03 (in particular).** Let `Λ_n` be full lattices of ranks `R_n ≥ 1` with polynomially
bounded rank, whose nonzero vectors have norm at least `c e^{δ n}` (`c, δ > 0`). Then for every
`κ < 2δ`, `h⁰_θ(Λ_n) ≤ exp(-e^{κ n})` for all large `n`. -/
theorem theta_vanishing_of_first_minimum (R : ℕ → ℕ) (hR1 : ∀ n, 1 ≤ R n) (A : ℝ) (p : ℕ)
    (hRpoly : ∀ n, (R n : ℝ) ≤ A * ((n : ℝ) + 1) ^ p)
    (Λ : ∀ n, Submodule ℤ (𝔼 (R n))) [∀ n, DiscreteTopology (Λ n)] [∀ n, IsZLattice ℝ (Λ n)]
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hmin : ∀ n, ∀ v ∈ Λ n, v ≠ 0 → c * Real.exp (δ * n) ≤ ‖v‖)
    {κ : ℝ} (hκ : κ < 2 * δ) :
    ∀ᶠ n : ℕ in atTop, h0 (Λ n) ≤ Real.exp (-Real.exp (κ * n)) := by
  set a : ℝ := π * c ^ 2 with ha
  have ha0 : 0 < a := by positivity
  -- (1) the rank condition
  have hev1 := eventually_poly_le_exp (2 * A * Real.log 5 / a) p (show 0 < 2 * δ by linarith)
  -- (2) the exponential gap
  have hgap : Tendsto (fun n : ℕ => Real.exp ((κ - 2 * δ) * n)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  have hev2 := hgap.eventually (gt_mem_nhds (show (0 : ℝ) < a / 4 by positivity))
  have hbig : Tendsto (fun n : ℕ => Real.exp (2 * δ * n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  have hev3 := hbig.eventually_ge_atTop (4 * Real.log 2 / a)
  filter_upwards [hev1, hev2, hev3] with n h1 h2 h3
  set ℓ := c * Real.exp (δ * n) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓsq : π * ℓ ^ 2 = a * Real.exp (2 * δ * n) := by
    rw [hℓ, mul_pow, ← Real.exp_nat_mul, ha]; push_cast; ring_nf
  haveI : Nontrivial (𝔼 (R n)) := by
    have : 0 < finrank ℝ (𝔼 (R n)) := by simpa using hR1 n
    exact Module.nontrivial_of_finrank_pos this
  have hcond1 : 2 * (finrank ℝ (𝔼 (R n)) : ℕ) * Real.log 5 ≤ π * ℓ ^ 2 := by
    rw [finrank_euclideanSpace_fin, hℓsq]
    have hR := hRpoly n
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h1' : 2 * A * Real.log 5 * ((n : ℝ) + 1) ^ p ≤ a * Real.exp (2 * δ * n) :=
      calc 2 * A * Real.log 5 * ((n : ℝ) + 1) ^ p
          = a * (2 * A * Real.log 5 / a * ((n : ℝ) + 1) ^ p) := by field_simp
        _ ≤ a * Real.exp (2 * δ * n) := mul_le_mul_of_nonneg_left h1 ha0.le
    have h2' := mul_le_mul_of_nonneg_right hR (show 0 ≤ 2 * Real.log 5 by positivity)
    linarith
  have hcond2 : π * ℓ ^ 2 / 2 ≥ Real.log 2 + Real.exp (κ * n) := by
    rw [hℓsq]
    have : Real.exp (κ * n) = Real.exp ((κ - 2 * δ) * n) * Real.exp (2 * δ * n) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have hL : Real.log 2 ≤ a / 4 * Real.exp (2 * δ * n) := by
      rw [div_le_iff₀ ha0] at h3; nlinarith
    have : Real.exp ((κ - 2 * δ) * n) * Real.exp (2 * δ * n) ≤
        a / 4 * Real.exp (2 * δ * n) :=
      mul_le_mul_of_nonneg_right h2.le (Real.exp_pos _).le
    nlinarith
  have hhalf : Real.exp (-(π * ℓ ^ 2 / 2)) ≤ 1 / 2 := by
    have hlog2 : Real.log 2 ≤ π * ℓ ^ 2 / 2 := by
      linarith [Real.exp_pos (κ * n)]
    calc Real.exp (-(π * ℓ ^ 2 / 2)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have htail := theta_tail_le (Λ n) hℓ0 (hmin n)
  have hser := packing_series_le hℓ0 hcond1 hhalf
  have hθ := one_le_theta (Λ n) one_pos
  calc h0 (Λ n) = Real.log (theta (Λ n) 1) := rfl
    _ ≤ theta (Λ n) 1 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    _ ≤ 2 * Real.exp (-(π * ℓ ^ 2 / 2)) := htail.trans hser
    _ = Real.exp (Real.log 2 - π * ℓ ^ 2 / 2) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg]; ring
    _ ≤ Real.exp (-Real.exp (κ * n)) := Real.exp_le_exp.2 (by linarith)

end ArithCoh
