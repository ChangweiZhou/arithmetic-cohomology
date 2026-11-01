module

public import RequestProject.Jorgenson.ForwardFiniteThetaDomination

/-!
# Nonvanishing of actual theta series on purely imaginary positive periods

UNCOMPILED CANDIDATE. Positivity of the actual summands supplies a quantitative
lower bound, without assuming theta nonvanishing. This applies to zero
characteristic and purely imaginary period forms; producing a marked compact
family with those periods remains a separate geometric obligation.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

theorem finiteThetaTerm_pure_imaginary (g : ℕ) (q : (Fin g → ℤ) → ℝ)
    (m : Fin g → ℤ) :
    finiteThetaTerm g (fun k => Complex.I * (q k : ℂ)) m =
      (Real.exp (-Real.pi * q m) : ℂ) := by
  unfold finiteThetaTerm
  have he : (Real.pi : ℂ) * Complex.I * (Complex.I * (q m : ℂ)) =
      ((-Real.pi * q m : ℝ) : ℂ) := by
    calc
      _ = (Real.pi : ℂ) * (Complex.I * Complex.I) * (q m : ℂ) := by ring
      _ = _ := by simp
  rw [he, ← Complex.ofReal_exp]

/-- The zero lattice vector contributes one, and all other terms are
strictly positive real numbers. Summability is derived from coercivity. -/
theorem finiteTheta_pure_imaginary_re_ge_one (g : ℕ)
    (q : (Fin g → ℤ) → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ m, c * (∑ i, (m i : ℝ) ^ 2) ≤ q m) (hq0 : q 0 = 0) :
    1 ≤ (∑' m : Fin g → ℤ,
      finiteThetaTerm g (fun k => Complex.I * (q k : ℂ)) m).re := by
  have hsc := finiteThetaTerm_summable g (fun k => Complex.I * (q k : ℂ))
    0 c 0 hc (by intro m; simpa using hq m)
  have hs : Summable (fun m : Fin g → ℤ => Real.exp (-Real.pi * q m)) := by
    apply Complex.summable_ofReal.mp
    exact hsc.congr (finiteThetaTerm_pure_imaginary g q)
  have hle := hs.le_tsum (0 : Fin g → ℤ) (fun _ _ => (Real.exp_pos _).le)
  simp only [hq0, mul_zero, Real.exp_zero] at hle
  rw [tsum_congr (finiteThetaTerm_pure_imaginary g q), ← Complex.ofReal_tsum,
    Complex.ofReal_re]
  exact hle

/-- Nonvanishing is proved for this actual theta series, not supplied
as a field or a hypothesis about its limiting value. -/
theorem finiteTheta_pure_imaginary_ne_zero (g : ℕ)
    (q : (Fin g → ℤ) → ℝ) (c : ℝ) (hc : 0 < c)
    (hq : ∀ m, c * (∑ i, (m i : ℝ) ^ 2) ≤ q m) (hq0 : q 0 = 0) :
    (∑' m : Fin g → ℤ,
      finiteThetaTerm g (fun k => Complex.I * (q k : ℂ)) m) ≠ 0 := by
  intro hzero
  have h := finiteTheta_pure_imaginary_re_ge_one g q c hc hq hq0
  rw [hzero, Complex.zero_re] at h
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) h

end ArithCoh.Jorgenson.ForwardThetaGaussian
