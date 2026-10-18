module

public import RequestProject.Archimedean.ZetaScalingLaw
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wentworth 2008 §3: modewise Neumann jump calculations

The Fourier scalar elimination below comes from the two boundary equations in
Proposition 3.5. It does not provide the harmonic extension, an inverse of the
operator on L²-zero-mean, trace-class convergence, or the BFK determinant
factorization. The zeta calibration explicitly assumes the two special zeta
values. The Dirichlet-series scaling reuses ZetaScaling.scaled_tsum.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourier

/-- Positive/negative Fourier radial weights. -/
def uPlus (a b : ℝ) : ℝ := (a + b) / 2
def uMinus (a b : ℝ) : ℝ := (a - b) / 2

/-- Annular reciprocal-power identity when a*b=1. -/
theorem uPlus_sq_sub_uMinus_sq (a b : ℝ) :
    (uPlus a b)^2 - (uMinus a b)^2 = a * b := by
  unfold uPlus uMinus
  ring

/-- Eliminate the exterior Neumann value between the two Fourier boundary
equations, obtaining the exact multiplier formula underlying Wentworth
2008 Proposition 3.5. All operator-theoretic prerequisites remain open. -/
theorem transfer_elimination
    (eps mode up um transfer outerNeumann innerNeumann : ℝ)
    (hmode : mode ≠ 0) (hum : um ≠ 0) (htransfer : transfer ≠ 0)
    (hunit : up^2 - um^2 = 1)
    (hE : transfer = up - (um / mode) * outerNeumann)
    (hJ : -eps * innerNeumann * transfer = mode * um - up * outerNeumann) :
    eps * innerNeumann = -(mode * up / um) + mode / (um * transfer) := by
  have hE' : um * outerNeumann = mode * (up - transfer) := by
    have hh : (um / mode) * outerNeumann = up - transfer := by
      linarith [hE]
    calc
      um * outerNeumann = mode * ((um / mode) * outerNeumann) := by
        field_simp [hmode]
      _ = mode * (up - transfer) := by rw [hh]
  have hmult :
      eps * innerNeumann * um * transfer = -mode * up * transfer + mode := by
    calc
      eps * innerNeumann * um * transfer =
          (-eps * innerNeumann * transfer) * (-um) := by ring
      _ = (mode * um - up * outerNeumann) * (-um) := by rw [hJ]
      _ = -(mode * um^2) + up * (um * outerNeumann) := by ring
      _ = -(mode * um^2) + up * (mode * (up - transfer)) := by rw [hE']
      _ = mode * (up^2 - um^2) - mode * up * transfer := by ring
      _ = -mode * up * transfer + mode := by rw [hunit]; ring
  calc
    eps * innerNeumann = (-mode * up * transfer + mode) / (um * transfer) := by
      apply (eq_div_iff (mul_ne_zero hum htransfer)).2
      calc
        (eps * innerNeumann) * (um * transfer) =
            eps * innerNeumann * um * transfer := by ring
        _ = -mode * up * transfer + mode := hmult
    _ = -(mode * up / um) + mode / (um * transfer) := by
      field_simp [hum, htransfer]

/-- Substitute the reciprocal radial powers in the preceding calculation. -/
theorem fourier_transfer_elimination
    (eps mode a b transfer outerNeumann innerNeumann : ℝ)
    (hmode : mode ≠ 0) (hreciprocal : a * b = 1)
    (hum : uMinus a b ≠ 0) (htransfer : transfer ≠ 0)
    (hE : transfer = uPlus a b - (uMinus a b / mode) * outerNeumann)
    (hJ : -eps * innerNeumann * transfer =
      mode * uMinus a b - uPlus a b * outerNeumann) :
    eps * innerNeumann =
      -(mode * uPlus a b / uMinus a b) + mode / (uMinus a b * transfer) := by
  apply transfer_elimination eps mode (uPlus a b) (uMinus a b)
      transfer outerNeumann innerNeumann hmode hum htransfer
  · rw [uPlus_sq_sub_uMinus_sq, hreciprocal]
  · exact hE
  · exact hJ

/-- Finite-radius multiplier: q=eps^(2|n|) is the radial contraction. -/
def annulusUniversalMultiplier (mode q : ℝ) : ℝ :=
  mode * (1 + q) / (1 - q)

/-- Exact correction to the universal limiting Fourier multiplier. -/
theorem annulusUniversalMultiplier_error (mode q : ℝ) (hq : q < 1) :
    annulusUniversalMultiplier mode q - mode = 2 * mode * q / (1 - q) := by
  have hden : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  unfold annulusUniversalMultiplier
  field_simp [hden]; ring

theorem annulusUniversalMultiplier_ge (mode q : ℝ)
    (hmode : 0 ≤ mode) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    mode ≤ annulusUniversalMultiplier mode q := by
  have h := annulusUniversalMultiplier_error mode q hq1
  have hnum : 0 ≤ 2 * mode * q :=
    mul_nonneg (mul_nonneg (by norm_num) hmode) hq0
  have hden : 0 ≤ 1 - q := le_of_lt (sub_pos.mpr hq1)
  have hp : 0 ≤ 2 * mode * q / (1 - q) := div_nonneg hnum hden
  linarith

/-- Single-mode bound, not yet trace-class summability. -/
theorem annulusUniversalMultiplier_error_le (mode q : ℝ)
    (hmode : 0 ≤ mode) (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) :
    annulusUniversalMultiplier mode q - mode ≤ 4 * mode * q := by
  have hq1 : q < 1 := by linarith
  rw [annulusUniversalMultiplier_error mode q hq1]
  have hden : 0 < 1 - q := by linarith
  apply (div_le_iff₀ hden).2
  have hfactor : 2 ≤ 4 * (1 - q) := by linarith
  have hp : 0 ≤ mode * q := mul_nonneg hmode hq0
  have hh := mul_le_mul_of_nonneg_right hfactor hp
  nlinarith [hh]

/-- Universal circle operator 2|V| has two copies of every eigenvalue 2(n+1).
This is merely the proved sum scaling, not yet analytic continuation. -/
theorem universalCircleZeta_tsum (s : ℂ) :
    (∑' n : ℕ, (2 : ℂ) *
      ((((2 : ℝ) * (n.succ : ℝ) : ℝ) : ℂ) ^ (-s))) =
      (2 : ℂ) * ((2 : ℂ) ^ (-s) *
        (∑' n : ℕ, (((n.succ : ℝ) : ℂ) ^ (-s)))) := by
  calc
    (∑' n : ℕ, (2 : ℂ) *
        ((((2 : ℝ) * (n.succ : ℝ) : ℝ) : ℂ) ^ (-s))) =
        (2 : ℂ) * (∑' n : ℕ,
          ((((2 : ℝ) * (n.succ : ℝ) : ℝ) : ℂ) ^ (-s))) := by
          rw [tsum_mul_left]
    _ = (2 : ℂ) * ((2 : ℂ) ^ (-s) *
        (∑' n : ℕ, (((n.succ : ℝ) : ℂ) ^ (-s)))) := by
      simpa only [Nat.cast_ofNat] using
        congrArg (fun z : ℂ => (2 : ℂ) * z)
          (ArithCoh.Archimedean.ZetaScaling.scaled_tsum
            (f := fun n : ℕ => (n.succ : ℝ)) 2 (by norm_num)
            (by intro n; positivity) s)

/-- From the two explicitly supplied classical zeta special values, compute
the universal jump-operator determinant-to-circumference ratio of 1/2.
This does not identify the actual Neumann jump operator's determinant. -/
theorem universalCircleDeterminant_ratio_half (zetaZero zetaDerivZero : ℝ)
    (h0 : zetaZero = -(1 / 2 : ℝ))
    (hd : zetaDerivZero = -Real.log (2 * Real.pi) / 2) :
    Real.exp (-((-2 * Real.log 2) * zetaZero + 2 * zetaDerivZero)) /
        (2 * Real.pi) = 1 / 2 := by
  subst zetaZero
  subst zetaDerivZero
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (ne_of_gt Real.pi_pos)]
  have hexponent :
      -((-2 * Real.log 2) * (-(1 / 2 : ℝ)) +
        2 * (-Real.log (2 * Real.pi) / 2)) = Real.log Real.pi := by
    rw [hlog]
    ring
  rw [hexponent, Real.exp_log Real.pi_pos]
  field_simp [ne_of_gt Real.pi_pos]

end ArithCoh.Archimedean.WentworthFourier

end
