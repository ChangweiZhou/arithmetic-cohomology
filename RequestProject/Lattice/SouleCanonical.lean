module

public import Mathlib

/-!
# Canonical first-minimum bounds and the asymptotic canonical minimum (S.01, S.03)

Conditional formal versions. The Soulé inequality F.06 and the canonical height window are
taken as hypotheses (they are external geometric inputs in the manuscript), and we prove:

* **S.01**: the "direct algebra" turning F.06 with `m = 2r(g-1)`, `α = r²W`, `a_P = r a` into the
  refined bound and the floor bound for `ν_r = log λ_{1,max}(M_r)`;
* **S.03**: from the refined lower bound and the point-evaluation upper bound (S.02), with a
  constant independent of the point, `ν_r/(r+1) → a = inf_P h(P)`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology

namespace ArithCoh

/-- **S.01 (canonical first-minimum lower bounds, algebraic part).** Let `g ≥ 2`, `r ≥ 1`,
`m = 2r(g-1)`. If the Soulé inequality `r²W + (m² - 2m)(r a) ≤ m²(ν + 1)` holds and
`W/(4g(g-1)) ≤ a`, then
`ν ≥ (r - 1/(g-1)) a + W/(4(g-1)²) - 1` and `ν ≥ (r+1) W/(4g(g-1)) - 1`. -/
theorem soule_canonical_bounds {g r W a ν : ℝ} (hg : 2 ≤ g) (hr : 1 ≤ r)
    (hsoule : r ^ 2 * W + ((2 * r * (g - 1)) ^ 2 - 2 * (2 * r * (g - 1))) * (r * a) ≤
      (2 * r * (g - 1)) ^ 2 * (ν + 1))
    (hwin : W / (4 * g * (g - 1)) ≤ a) :
    (r - 1 / (g - 1)) * a + W / (4 * (g - 1) ^ 2) - 1 ≤ ν ∧
      (r + 1) * W / (4 * g * (g - 1)) - 1 ≤ ν := by
  have hG : 0 < g - 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hm : 0 < (2 * r * (g - 1)) ^ 2 := by positivity
  have h1 : (r - 1 / (g - 1)) * a + W / (4 * (g - 1) ^ 2) - 1 ≤ ν := by
    have key : (r - 1 / (g - 1)) * a + W / (4 * (g - 1) ^ 2) - 1 =
        (r ^ 2 * W + ((2 * r * (g - 1)) ^ 2 - 2 * (2 * r * (g - 1))) * (r * a) -
          (2 * r * (g - 1)) ^ 2) / (2 * r * (g - 1)) ^ 2 := by
      field_simp
      ring
    rw [key, div_le_iff₀ hm]
    linarith
  refine ⟨h1, ?_⟩
  have hc : 0 ≤ r - 1 / (g - 1) := by
    have : 1 / (g - 1) ≤ 1 := by rw [div_le_one hG]; linarith
    linarith
  have h2 : (r - 1 / (g - 1)) * (W / (4 * g * (g - 1))) ≤ (r - 1 / (g - 1)) * a :=
    mul_le_mul_of_nonneg_left hwin hc
  have h3 : (r + 1) * W / (4 * g * (g - 1)) =
      (r - 1 / (g - 1)) * (W / (4 * g * (g - 1))) + W / (4 * (g - 1) ^ 2) := by
    have hg0 : 0 < g := by linarith
    field_simp
    ring
  linarith

/-- **S.03 (the asymptotic canonical minimum, conditional form).** Let `h : ι → ℝ` be the
canonical height on algebraic points, with infimum `a` (the upper bound below forces `h` to be
bounded below, so no separate boundedness hypothesis is needed). Suppose that for all
`r ≥ 1` the refined lower bound `ν_r ≥ (r - 1/(g-1)) a + W/(4(g-1)²) - 1` holds (S.01), and that
for all points `P`,
`ν_r ≤ (r+1) h(P) + log(2 b R_r C √(r+1))` with `R_r = d(2r+1)(g-1)` (S.02), where `b, C, d > 0`
do not depend on `P`. Then `ν_r/(r+1) → a`. -/
theorem canonical_minimum_limit {g W b C d : ℝ} (hg : 2 ≤ g) (hb : 0 < b) (hC : 0 < C)
    (hd : 0 < d) {ι : Type*} [Nonempty ι] (h : ι → ℝ)
    (ν : ℕ → ℝ)
    (hlow : ∀ r : ℕ, 1 ≤ r →
      ((r : ℝ) - 1 / (g - 1)) * (⨅ P, h P) + W / (4 * (g - 1) ^ 2) - 1 ≤ ν r)
    (hup : ∀ r : ℕ, 1 ≤ r → ∀ P, ν r ≤ ((r : ℝ) + 1) * h P +
      Real.log (2 * b * (d * (2 * (r : ℝ) + 1) * (g - 1)) * C * √((r : ℝ) + 1))) :
    Tendsto (fun r : ℕ => ν r / ((r : ℝ) + 1)) atTop (𝓝 (⨅ P, h P)) := by
  set a := ⨅ P, h P with ha
  have hG : 0 < g - 1 := by linarith
  set K := 2 * b * d * (g - 1) * C with hK
  have hK0 : 0 < K := by positivity
  have hn1 : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlogdiv : Tendsto (fun r : ℕ => Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn1
  have hinv : Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp hn1
  -- upper envelope
  have hupper : Tendsto (fun r : ℕ =>
      a + (Real.log (3 * K) * (1 / ((r : ℝ) + 1)) +
        2 * (Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1)))) atTop (𝓝 a) := by
    have := ((hinv.const_mul (Real.log (3 * K))).add (hlogdiv.const_mul 2)).const_add a
    simpa using this
  -- lower envelope
  have hlower : Tendsto (fun r : ℕ => a - (1 / (g - 1) + 1) * a * (1 / ((r : ℝ) + 1)) +
      (W / (4 * (g - 1) ^ 2) - 1) * (1 / ((r : ℝ) + 1))) atTop (𝓝 a) := by
    have := ((hinv.const_mul ((1 / (g - 1) + 1) * a)).const_sub a).add
      (hinv.const_mul (W / (4 * (g - 1) ^ 2) - 1))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hr1]
    have := hlow r hr
    have e : (a - (1 / (g - 1) + 1) * a * (1 / ((r : ℝ) + 1)) +
        (W / (4 * (g - 1) ^ 2) - 1) * (1 / ((r : ℝ) + 1))) * ((r : ℝ) + 1) =
        ((r : ℝ) - 1 / (g - 1)) * a + W / (4 * (g - 1) ^ 2) - 1 := by
      field_simp; ring
    rw [e]; exact this
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    set L := Real.log (2 * b * (d * (2 * (r : ℝ) + 1) * (g - 1)) * C * √((r : ℝ) + 1)) with hL
    -- `ν_r - L ≤ (r+1) a`
    have hinf : (ν r - L) / ((r : ℝ) + 1) ≤ a := by
      apply le_ciInf
      intro P
      rw [div_le_iff₀ hr1]
      have := hup r hr P
      linarith
    -- `L ≤ log(3K) + 2 log(r+1)`
    have hLb : L ≤ Real.log (3 * K) + 2 * Real.log ((r : ℝ) + 1) := by
      have hsq : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have hpos : 0 < 2 * b * (d * (2 * (r : ℝ) + 1) * (g - 1)) * C * √((r : ℝ) + 1) := by
        positivity
      have hle : 2 * b * (d * (2 * (r : ℝ) + 1) * (g - 1)) * C * √((r : ℝ) + 1) ≤
          3 * K * ((r : ℝ) + 1) ^ 2 := by
        have h21 : 2 * (r : ℝ) + 1 ≤ 3 * ((r : ℝ) + 1) := by linarith
        calc 2 * b * (d * (2 * (r : ℝ) + 1) * (g - 1)) * C * √((r : ℝ) + 1)
            = K * (2 * (r : ℝ) + 1) * √((r : ℝ) + 1) := by rw [hK]; ring
          _ ≤ K * (3 * ((r : ℝ) + 1)) * ((r : ℝ) + 1) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h21 hK0.le) hsq (by positivity)
                (by positivity)
          _ = 3 * K * ((r : ℝ) + 1) ^ 2 := by ring
      calc L ≤ Real.log (3 * K * ((r : ℝ) + 1) ^ 2) := Real.log_le_log hpos hle
        _ = Real.log (3 * K) + 2 * Real.log ((r : ℝ) + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have e : ν r / ((r : ℝ) + 1) = (ν r - L) / ((r : ℝ) + 1) + L / ((r : ℝ) + 1) := by
      field_simp; ring
    rw [e]
    have hLdiv : L / ((r : ℝ) + 1) ≤ Real.log (3 * K) * (1 / ((r : ℝ) + 1)) +
        2 * (Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1)) := by
      rw [div_le_iff₀ hr1]
      have : (Real.log (3 * K) * (1 / ((r : ℝ) + 1)) +
          2 * (Real.log ((r : ℝ) + 1) / ((r : ℝ) + 1))) * ((r : ℝ) + 1) =
          Real.log (3 * K) + 2 * Real.log ((r : ℝ) + 1) := by field_simp
      rw [this]; exact hLb
    linarith

end ArithCoh
