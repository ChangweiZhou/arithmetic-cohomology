module

public import RequestProject.Faltings.Calculus.DivisorZetaUnitBalancedL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Faltings 1984 p.421: the RIGHT-direction arithmetic-zeta term comparison

Once the Green product and unit balancing produce the squared real norm
  S <= k * exp(2 * (lambda/k + C))
(where k=[K:Q] and lambda is Faltings's sum of log-norm means),
the original divisor term is bounded above by the Epstein-style
lattice term, with exponent -s*r*k/2 on the normalized squared norm:

  exp(-s*r*lambda)
    <= exp(s*r*k*C) * (S/k)^(-s*r*k/2).

The positive scalar factor depends only on K, the fixed degree,
the original Green upper bound and the unit lattice covering radius.
This is NOT the reverse Jensen inequality: it comes from bounded
Green products AND Dirichlet-unit balancing.

The source below derives the negative-exponent inequality using actual
Real.log/Real.exp/Real.rpow. Its hNormUpper premise must be supplied
by the preceding two source-specific producer modules on the true
complex fibre; no claim that this geometric instantiation is already
finished is made here.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- The numerical content of the missing upper comparison in Faltings
§8: no reversed use of Jensen, no assumed zeta-series inequality. -/
theorem arithmeticDivisorTerm_le_balancedEpstein
    (s r k lambda C S : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hk : 0 < k) (hS : 0 < S)
    (hNormUpper : S ≤ k * Real.exp (2 * (lambda / k + C))) :
    Real.exp (-(s * r) * lambda) ≤
      Real.exp ((s * r) * k * C) *
        (S / k) ^ (-(s * r * k / 2)) := by
  have hSk : 0 < S / k := div_pos hS hk
  have hDiv : S / k ≤ Real.exp (2 * (lambda / k + C)) := by
    apply (div_le_iff₀ hk).2
    calc
      S ≤ k * Real.exp (2 * (lambda / k + C)) := hNormUpper
      _ = Real.exp (2 * (lambda / k + C)) * k := by ring
  have hLog : Real.log (S / k) ≤ 2 * (lambda / k + C) := by
    calc
      _ ≤ Real.log (Real.exp (2 * (lambda / k + C))) :=
        Real.log_le_log hSk hDiv
      _ = 2 * (lambda / k + C) := Real.log_exp _
  have hNonneg : 0 ≤ s * r * k / 2 := by positivity
  have hProd := mul_le_mul_of_nonneg_left hLog hNonneg
  have hIdentity :
      (s * r * k / 2) * (2 * (lambda / k + C)) =
        (s * r) * lambda + (s * r) * k * C := by
    field_simp [ne_of_gt hk]
    ring
  rw [hIdentity] at hProd
  have hExp : -(s * r) * lambda ≤
      (s * r) * k * C - (s * r * k / 2) * Real.log (S / k) := by
    linarith
  calc
    Real.exp (-(s * r) * lambda) ≤
        Real.exp ((s * r) * k * C -
          (s * r * k / 2) * Real.log (S / k)) :=
      Real.exp_le_exp.mpr hExp
    _ = Real.exp ((s * r) * k * C) *
        (S / k) ^ (-(s * r * k / 2)) := by
      rw [Real.rpow_def_of_pos hSk]
      rw [← Real.exp_add]
      congr 1
      ring

end ArithCoh.Faltings.Calculus
