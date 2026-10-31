module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The rectangle boundary integral of `1/(W - a)`

For a point `a` strictly inside the rectangle `[x₀,x₁] × [y₀,y₁]`, the counter-clockwise boundary
integral of `1/(W - a)`, written in the edge form of Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, equals `2πi`. The proof integrates
each edge with an explicit branch of the logarithm.
-/

@[expose] public noncomputable section

open Complex intervalIntegral

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

theorem log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = Real.pi * I := by
  apply Complex.ext <;> simp [log_re, log_im, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hu]

theorem log_neg_sub_log_of_im_neg {v : ℂ} (hv : v.im < 0) : log (-v) - log v = Real.pi * I := by
  apply Complex.ext <;> simp [log_re, log_im, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hv]

/-- **The rectangle winding integral.** -/
theorem rect_boundary_inv_sub (x₀ x₁ y₀ y₁ : ℝ) (a : ℂ) (hx₀ : x₀ < a.re) (hx₁ : a.re < x₁)
    (hy₀ : y₀ < a.im) (hy₁ : a.im < y₁) :
    (∫ x : ℝ in x₀..x₁, 1 / ((x : ℂ) + y₀ * I - a)) -
      (∫ x : ℝ in x₀..x₁, 1 / ((x : ℂ) + y₁ * I - a)) +
      I • (∫ y : ℝ in y₀..y₁, 1 / ((x₁ : ℂ) + y * I - a)) -
      I • (∫ y : ℝ in y₀..y₁, 1 / ((x₀ : ℂ) + y * I - a)) = 2 * Real.pi * I := by
  -- horizontal edges
  have hor : ∀ c : ℝ, c ≠ a.im → (∫ x : ℝ in x₀..x₁, 1 / ((x : ℂ) + c * I - a)) =
      log ((x₁ : ℂ) + c * I - a) - log ((x₀ : ℂ) + c * I - a) := by
    intro c hc
    have hne : ∀ x : ℝ, ((x : ℂ) + c * I - a) ≠ 0 := by
      intro x h
      have := congrArg Complex.im h
      simp at this
      exact hc (by linarith)
    have hsl : ∀ x : ℝ, ((x : ℂ) + c * I - a) ∈ slitPlane := by
      intro x
      apply Or.inr
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, ne_eq]
      exact sub_ne_zero.mpr hc
    apply integral_eq_sub_of_hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + c * I - a) 1 x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.add_const (c * I : ℂ)).sub_const a
      simpa [one_div] using h1.clog_real (hsl x)
    · apply Continuous.intervalIntegrable
      exact continuous_const.div (by fun_prop) hne
  -- vertical edges, right side branch
  have ver : ∀ c : ℝ, a.re < c → (∫ y : ℝ in y₀..y₁, I * (1 / ((c : ℂ) + y * I - a))) =
      log ((c : ℂ) + y₁ * I - a) - log ((c : ℂ) + y₀ * I - a) := by
    intro c hc
    have hsl : ∀ y : ℝ, ((c : ℂ) + y * I - a) ∈ slitPlane := by
      intro y
      apply Or.inl
      simp
      linarith
    have hne : ∀ y : ℝ, ((c : ℂ) + y * I - a) ≠ 0 := fun y => slitPlane_ne_zero (hsl y)
    apply integral_eq_sub_of_hasDerivAt
    · intro y _
      have h1 : HasDerivAt (fun t : ℝ => (c : ℂ) + t * I - a) I y := by
        have := (((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)).sub_const a
        simpa using this
      have := h1.clog_real (hsl y)
      simpa [div_eq_mul_inv] using this
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) hne)
  -- vertical edges, left side branch
  have verl : ∀ c : ℝ, c < a.re → (∫ y : ℝ in y₀..y₁, I * (1 / ((c : ℂ) + y * I - a))) =
      log (a - c - y₁ * I) - log (a - c - y₀ * I) := by
    intro c hc
    have hsl : ∀ y : ℝ, (a - c - y * I) ∈ slitPlane := by
      intro y
      apply Or.inl
      simp
      linarith
    have hne : ∀ y : ℝ, ((c : ℂ) + y * I - a) ≠ 0 := by
      intro y h
      apply slitPlane_ne_zero (hsl y)
      linear_combination -h
    apply integral_eq_sub_of_hasDerivAt
    · intro y _
      have h1 : HasDerivAt (fun t : ℝ => a - c - t * I) (-I) y := by
        have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_sub (a - c)
        simpa using this
      have := h1.clog_real (hsl y)
      convert this using 1
      rw [show a - (c : ℂ) - y * I = -((c : ℂ) + y * I - a) by ring, div_neg, neg_div, neg_neg]
      ring
    · apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) hne)
  rw [hor y₀ (by linarith), hor y₁ (by linarith), smul_eq_mul, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul, ver x₁ hx₁, verl x₀ hx₀]
  have e1 : log ((x₀ : ℂ) + y₁ * I - a) - log (a - x₀ - y₁ * I) = Real.pi * I := by
    have := log_sub_log_neg_of_im_pos (u := (x₀ : ℂ) + y₁ * I - a) (by simp; linarith)
    rwa [show -((x₀ : ℂ) + y₁ * I - a) = a - x₀ - y₁ * I by ring] at this
  have e2 : log (a - x₀ - y₀ * I) - log ((x₀ : ℂ) + y₀ * I - a) = Real.pi * I := by
    have := log_neg_sub_log_of_im_neg (v := (x₀ : ℂ) + y₀ * I - a) (by simp; linarith)
    rwa [show -((x₀ : ℂ) + y₀ * I - a) = a - x₀ - y₀ * I by ring] at this
  linear_combination e1 + e2

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
