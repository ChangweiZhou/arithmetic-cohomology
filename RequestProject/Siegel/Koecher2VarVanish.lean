import RequestProject.Siegel.Koecher2VarCoeff

/-! # Koecher's vanishing of negative coefficients

* `coeff2_transform`: the unipotent map sends the `(k, l)` coefficient to the
  `(k, l - 2km)` one, with a factor of norm `exp(2π(km² - lm)/N)`;
* `coeff2_neg_zero`: hence all coefficients with `k < 0` vanish.
-/

open Complex Set intervalIntegral MeasureTheory
open scoped Interval Real

noncomputable section
namespace ArithCoh.Siegel

namespace KoecherHyp

variable {F : ℂ → ℂ → ℂ} {N : ℕ}

theorem koecherChar_add (p : ℝ) (k : ℤ) (a b : ℂ) :
    koecherChar p k (a + b) = koecherChar p k a * koecherChar p k b := by
  unfold koecherChar; rw [← Complex.exp_add]; congr 1; ring

/-- **Transformation law** of the two-variable coefficients under the unipotent map. -/
theorem coeff2_transform (hF : KoecherHyp F N) (k l : ℤ) (n : ℕ) {y v : ℝ} (h : v ^ 2 < y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ koecherCoeff2 F N k l y v =
      c⁻¹ * (koecherChar N k (-(((n * N : ℕ) : ℂ) ^ 2 * I)) *
        koecherChar N (l - 2 * k * (n * N : ℕ)) (-(((n * N : ℕ) : ℂ) * I))) *
      koecherCoeff2 F N k (l - 2 * k * (n * N : ℕ))
        (y + 2 * (n * N : ℕ) * v + ((n * N : ℕ) : ℝ) ^ 2) (v + (n * N : ℕ)) := by
  obtain ⟨c, hc, hU⟩ := hF.per_U n
  refine ⟨c, hc, ?_⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hF.pos
  set m : ℕ := n * N with hm
  set l' : ℤ := l - 2 * k * m
  set Y' : ℝ := y + 2 * m * v + (m : ℝ) ^ 2
  set K0 : ℂ := koecherChar N k (-((m : ℂ) ^ 2 * I)) * koecherChar N l' (-((m : ℂ) * I))
  have hY' : (v + m) ^ 2 < Y' := by simp only [Y']; nlinarith
  -- pointwise identity
  have hpt : ∀ u x : ℝ, F (x + y * I) (u + v * I) * koecherChar N k (x + y * I) *
      koecherChar N l (u + v * I) = c⁻¹ * K0 *
      (F (((x + 2 * m * u : ℝ) : ℂ) + Y' * I) (u + (v + m : ℝ) * I) *
        koecherChar N k (((x + 2 * m * u : ℝ) : ℂ) + Y' * I) *
        koecherChar N l' (u + (v + m : ℝ) * I)) := by
    intro u x
    have hU' := hU (x + y * I) (u + v * I) (dom_mk h)
    have e1 : (x + y * I : ℂ) + 2 * (m : ℂ) * (u + v * I) + (m : ℂ) ^ 2 * I =
        ((x + 2 * m * u : ℝ) : ℂ) + Y' * I := by simp only [Y']; push_cast; ring
    have e2 : (u + v * I : ℂ) + (m : ℂ) * I = u + (v + m : ℝ) * I := by push_cast; ring
    rw [e1, e2] at hU'
    rw [hU']
    have eχ : koecherChar N k (x + y * I) * koecherChar N l (u + v * I) =
        K0 * (koecherChar N k (((x + 2 * m * u : ℝ) : ℂ) + Y' * I) *
          koecherChar N l' (u + (v + m : ℝ) * I)) := by
      simp only [K0, koecherChar, ← Complex.exp_add, l', Y']
      congr 1; push_cast; ring
    rw [mul_assoc, eχ]
    generalize F (x + y * I) (u + v * I) = A
    generalize koecherChar N k (((x + 2 * m * u : ℝ) : ℂ) + Y' * I) = a
    generalize koecherChar N l' (u + (v + m : ℝ) * I) = b
    field_simp
  unfold koecherCoeff2 koecherCoeff
  have hL : (∫ u in (0 : ℝ)..N, (∫ x in (0 : ℝ)..N, F (x + y * I) (u + v * I) *
      koecherChar N k (x + y * I)) * koecherChar N l (u + v * I)) =
      ∫ u in (0 : ℝ)..N, c⁻¹ * K0 * ((∫ x in (0 : ℝ)..N,
        F (x + Y' * I) (u + (v + m : ℝ) * I) * koecherChar N k (x + Y' * I)) *
          koecherChar N l' (u + (v + m : ℝ) * I)) := by
    apply intervalIntegral.integral_congr; intro u _
    simp only
    rw [← intervalIntegral.integral_mul_const]
    set G : ℝ → ℂ := fun x : ℝ => F (x + Y' * I) (u + (v + m : ℝ) * I) *
        koecherChar N k (x + Y' * I) with hGdef
    have hG : Function.Periodic G N := by
      intro x
      simp only [hGdef]
      have := hF.per_z (x + Y' * I) (u + (v + m : ℝ) * I) (dom_mk hY')
      have h2 := koecherChar_add_period hNpos k (x + Y' * I)
      push_cast at this h2 ⊢
      rw [show (x : ℂ) + N + Y' * I = (x + Y' * I) + N by ring, this,
        show (x + Y' * I : ℂ) + N = N + (x + Y' * I) by ring, h2]
    have hshift : ∫ x in (0:ℝ)..N, G (x + 2 * m * u) = ∫ x in (0:ℝ)..N, G x := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (N : ℝ)]
      have := hG.intervalIntegral_add_eq (2 * m * u) 0
      rwa [zero_add] at this
    rw [← hshift, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro x _
    simp only [hGdef]
    rw [hpt u x]
  rw [hL, intervalIntegral.integral_const_mul]


theorem norm_koecherChar_neg_mul_I (p : ℝ) (hp : 0 < p) (k : ℤ) (t : ℝ) :
    ‖koecherChar p k (-((t : ℂ) * I))‖ = Real.exp (-(2 * π * k * t / p)) := by
  have := norm_koecherChar p hp k 0 (-t)
  push_cast at this
  rw [show -((t : ℂ) * I) = 0 + -(t : ℂ) * I by ring, this]; congr 1; ring

/-- Uniform bound for the coefficients at height `(1, 0)`. -/
theorem coeff2_bound (hF : KoecherHyp F N) (k : ℤ) :
    ∃ K : ℝ, ∀ l : ℤ, ‖koecherCoeff2 F N k l 1 0‖ ≤ K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hF.pos
  have hc := hF.cont_line (y := 1) (v := 0) (by norm_num)
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Set.Icc (0:ℝ) N ×ˢ Set.Icc (0:ℝ) N)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨S * Real.exp (2 * π * k * 1 / N) * N * N, fun l => ?_⟩
  unfold koecherCoeff2
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (N : ℝ))
    (f := fun u : ℝ => koecherCoeff (fun z => F z (u + (0:ℝ) * I)) N k 1 *
      koecherChar N l (u + (0:ℝ) * I)) (C := S * Real.exp (2 * π * k * 1 / N) * N) (by
      intro u hu
      have hu' : u ∈ Set.Icc (0:ℝ) N := by
        have := Set.uIoc_subset_uIcc hu; rwa [Set.uIcc_of_le hNpos.le] at this
      rw [norm_mul, norm_koecherChar N hNpos, mul_zero, zero_div, Real.exp_zero, mul_one]
      refine norm_koecherCoeff_le hNpos k 1 S (fun x hx => ?_)
      rw [Set.uIcc_of_le hNpos.le] at hx
      exact hS (x, u) ⟨hx, hu'⟩)
  simpa [abs_of_pos hNpos] using this

/-- **Koecher's vanishing**: the coefficients with `k < 0` vanish. -/
theorem coeff2_neg_zero (hF : KoecherHyp F N) {k : ℤ} (hk : k < 0) (l : ℤ) :
    koecherCoeff2 F N k l 1 0 = 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hF.pos
  obtain ⟨K, hK⟩ := coeff2_bound hF k
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK l)
  have hbd : ∀ n : ℕ, ‖koecherCoeff2 F N k l 1 0‖ ≤
      K * Real.exp (2 * π * (k * ((n * N : ℕ) : ℝ) ^ 2 - l * ((n * N : ℕ) : ℝ)) / N) := by
    intro n
    obtain ⟨c, hc, he⟩ := coeff2_transform hF k l n (y := 1) (v := 0) (by norm_num)
    have hm2 : (0:ℝ) ≤ ((n * N : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have e1 : koecherCoeff2 F N k (l - 2 * k * (n * N : ℕ))
        (1 + 2 * ((n * N : ℕ) : ℝ) * 0 + ((n * N : ℕ) : ℝ) ^ 2) (0 + ((n * N : ℕ) : ℝ)) =
        koecherCoeff2 F N k (l - 2 * k * (n * N : ℕ)) 1 0 := by
      rw [coeff2_shift_v hF _ _ (v₂ := 0) (by nlinarith) (by nlinarith),
        coeff2_shift_y hF _ _ (y₂ := 1) (by nlinarith) (by norm_num)]
    have h1 := norm_koecherChar_neg_mul_I N hNpos k (((n * N : ℕ) : ℝ) ^ 2)
    have h2 := norm_koecherChar_neg_mul_I N hNpos (l - 2 * k * (n * N : ℕ)) ((n * N : ℕ) : ℝ)
    push_cast at h1 h2 he e1 ⊢
    rw [he, e1, norm_mul, norm_mul, norm_inv, hc, inv_one, one_mul, norm_mul, h1, h2,
      ← Real.exp_add, mul_comm]
    refine mul_le_mul (hK _) (le_of_eq ?_) (by positivity) hK0
    congr 1; ring
  have hlim : Filter.Tendsto (fun n : ℕ => K * Real.exp (-(2 * π / N) * n)) Filter.atTop
      (nhds 0) := by
    have : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 * π / N) * n)) Filter.atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      apply Filter.Tendsto.const_mul_atTop_of_neg (by have := Real.pi_pos; simp; positivity)
      exact tendsto_natCast_atTop_atTop
    simpa using this.const_mul K
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖koecherCoeff2 F N k l 1 0‖ ≤
      K * Real.exp (-(2 * π / N) * n) := by
    rw [Filter.eventually_atTop]
    refine ⟨l.natAbs + 1, fun n hn => (hbd n).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
    have hm : (n : ℝ) ≤ ((n * N : ℕ) : ℝ) := by
      push_cast
      have : (1:ℝ) ≤ N := by exact_mod_cast hF.pos
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hn' : (l.natAbs : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hlabs : -(l : ℝ) ≤ l.natAbs := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact neg_le_abs _
    have hk1 : (k : ℝ) ≤ -1 := by
      have : k ≤ -1 := by omega
      exact_mod_cast this
    set m : ℝ := ((n * N : ℕ) : ℝ)
    have hm0 : 0 ≤ m := by positivity
    have a1 : (k : ℝ) * m ^ 2 ≤ -m ^ 2 := by nlinarith [sq_nonneg m]
    have a2 : -(l : ℝ) * m ≤ l.natAbs * m := mul_le_mul_of_nonneg_right hlabs hm0
    have a3 : (l.natAbs : ℝ) * m ≤ (m - 1) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have key : (k : ℝ) * m ^ 2 - l * m ≤ -n := by nlinarith
    calc 2 * π * (k * m ^ 2 - l * m) / N ≤ 2 * π * (-n) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left key (by positivity)) hNpos.le
      _ = -(2 * π / N) * n := by ring
  have := ge_of_tendsto hlim hev
  exact norm_le_zero_iff.mp this

end KoecherHyp

end ArithCoh.Siegel
