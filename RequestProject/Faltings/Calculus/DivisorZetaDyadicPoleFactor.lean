module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Faltings (1984), §8, pp.421–422: normalized dyadic pole factor

For a fixed-dimensional lattice, packing into dyadic annuli produces a
geometric majorant with ratio exp(-t), where
  t = (s*r*[K:Q] - rank_R) * log 2.
As s decreases to the critical exponent, its sum has a denominator
  1 - exp(-t).
The exact estimate below proves that multiplying by the pole-distance
cancels the geometric divergence *uniformly*, without assuming a
bounded zeta series or a residue statement.

A separate geometry-of-numbers bound must control shell cardinalities;
this elementary lemma is the needed analytic factor, not that missing
geometric theorem. It uses no spectral-zeta machinery.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- The geometric-series simple-pole normalization is uniformly
bounded on (0,1]. This is the numerical bridge required for an
E-uniform renormalized fixed-class bound near the leading pole. -/
theorem dyadicPoleFactor_le_two
    (t : ℝ) (ht : 0 < t) (htOne : t ≤ 1) :
    t / (1 - Real.exp (-t)) ≤ 2 := by
  have hExp : 1 + t ≤ Real.exp t := by
    simpa only [add_comm] using Real.add_one_le_exp t
  have hNeg : 0 < Real.exp (-t) := Real.exp_pos _
  have hProd : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hMain : (1 + t) * Real.exp (-t) ≤ 1 := by
    calc
      (1 + t) * Real.exp (-t) ≤
          Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hExp hNeg.le
      _ = 1 := hProd
  have hDen : 0 < 1 - Real.exp (-t) := by
    nlinarith [mul_pos ht hNeg, hMain]
  have hNum : t ≤ (1 + t) * (1 - Real.exp (-t)) := by
    nlinarith [hMain]
  have hRatio : t / (1 - Real.exp (-t)) ≤ 1 + t :=
    (div_le_iff₀ hDen).2 hNum
  linarith

end ArithCoh.Faltings.Calculus
