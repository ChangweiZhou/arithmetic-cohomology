module

public import RequestProject.Archimedean.WentworthConstants_Defs

/-!
# Wentworth constants — identities (split part 2 of 4)

The constant *identities* relating the definitions in
`WentworthConstants_Defs`: Remark 1.5's `a₀ = c₀ − c₁`, the `4·log(2π)`
qualification of the 2008 raw formula, Jorgenson's sign convention, the
corrected Proposition 3.3, the Gillet–Soulé reconciliation, and the
`ε_{g,d}` recursion. All proved by `ring` after unfolding.

Assembly: `RequestProject.Archimedean.WentworthConstants` re-exports this.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

variable (ζd : ℝ)

/-- Wentworth 2008, Remark 1.5: `a₀ = c₀ − c₁`. -/
theorem bose_a0_eq_c0_sub_c1 : boseA0 ζd = wC0 ζd - wC1 := by
  simp only [boseA0, wC0, wC1]; ring

/-- The 2008 raw `a₀` differs from Jorgenson's by `4·log(2π)` at the level of
raw formulas (route-analysis qualification; do not cite Remark 1.5 alone). -/
theorem bose_a0_vs_jorgenson :
    boseA0 ζd = jorgensonA0 ζd + 4 * Real.log (2 * Real.pi) := by
  simp only [boseA0, jorgensonA0]; ring

/-- Jorgenson's sign convention is the negation of the addendum's
(addendum: "we again note the difference in sign"). -/
theorem jorgenson_neg_deligne : jorgensonA0 ζd = -deligneA0 ζd := by
  simp only [jorgensonA0, deligneA0]; ring

/-- Addendum Proposition 3.3, **corrected**: `a(g) + c_g + 4(g+1)·log(2π) = 0`.
The printed `4π(g+1)` carries a stray `π` (verified on the rendered page);
the `π`-free form is what Remark 3.4's computation and the definitions give. -/
theorem prop33_corrected (g : ℕ) :
    deligneAg ζd g + wCg ζd g
      + 4 * ((g : ℝ) + 1) * Real.log (2 * Real.pi) = 0 := by
  simp only [deligneAg, deligneA0, wCg, wC0, wC1]
  ring

/-- Addendum §4: Gillet–Soulé reconciliation,
`ã(g) = a(g) − 2(1−g)·log2 − 2(1−g)·log(2π)`. The three normalization
differences (½·□_Laplacian, 1/(2π) in L²-norms, doubled canonical metric)
are analytic content; the resulting constant identity is proved here. -/
theorem gillet_soule_reconciliation (g : ℕ) :
    gilletSouleAg ζd g = deligneAg ζd g
      - 2 * (1 - (g : ℝ)) * Real.log 2
      - 2 * (1 - (g : ℝ)) * Real.log (2 * Real.pi) := by
  simp only [gilletSouleAg, gilletSouleA0, deligneAg, deligneA0]
  ring

/-- Addendum §2: `ε_{g,g} = (2π)⁻¹` (from `1 = 2π·ε_{g,g}`). -/
theorem epsGd_self (g : ℕ) : epsGd g g = (2 * Real.pi) ^ (-1 : ℝ) := by
  simp only [epsGd]
  congr 1
  ring

/-- Addendum §2: `ε_{g,d+1} = (2π)⁻¹·ε_{g,d}` for `d ≥ g`. -/
theorem epsGd_succ (g d : ℕ) :
    epsGd g (d + 1) = (2 * Real.pi) ^ (-1 : ℝ) * epsGd g d := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [epsGd]
  push_cast
  rw [show (g : ℝ) - 1 - ((d : ℝ) + 1)
      = (-1 : ℝ) + ((g : ℝ) - 1 - (d : ℝ)) by ring,
    Real.rpow_add h2pi]

end ArithCoh.Archimedean.Wentworth
