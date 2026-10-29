module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wentworth constants — definitions (split part 1 of 4)

The constant *definitions* from the two background papers (Wentworth 2008,
"Precise Constants in Bosonization Formulas I"; Wentworth addendum to the
Dolbeault-Laplacian gluing paper). Pure definitions, no theorems.

Assembly: `RequestProject.Archimedean.WentworthConstants` re-exports this
together with `WentworthConstants_Identities` and
`WentworthConstants_Bosonization`. Import the assembly (or this file
directly for the definitions alone).

The real number `ζd` is the parameter `ζ'(−1)`; every identity is linear in it.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

-- `ζ'(−1)`: derivative of the Riemann zeta function at `−1`.
-- Kept as an explicit parameter; all identities are linear in it.
variable (ζd : ℝ)

/-- Wentworth 2008, Theorem 1.3: `c₁ = −8·log(2π)`. -/
def wC1 : ℝ := -8 * Real.log (2 * Real.pi)

/-- Wentworth 2008, Theorem 1.3: `c₀ = −24ζ'(−1) + 1 − 6·log(2π) − 2·log2`. -/
def wC0 : ℝ := -24 * ζd + 1 - 6 * Real.log (2 * Real.pi) - 2 * Real.log 2

/-- Wentworth 2008, Theorem 1.3: `c_g = (1−g)·c₀ + g·c₁`. -/
def wCg (g : ℕ) : ℝ := (1 - (g : ℝ)) * wC0 ζd + (g : ℝ) * wC1

/-- Addendum, equation (19): `a(0) = 24ζ'(−1) − 1 + 2·log2 + 2·log(2π)`. -/
def deligneA0 : ℝ := 24 * ζd - 1 + 2 * Real.log 2 + 2 * Real.log (2 * Real.pi)

/-- Addendum, equation (19): Deligne's constant `a(g) = (1−g)·a(0)`. -/
def deligneAg (g : ℕ) : ℝ := (1 - (g : ℝ)) * deligneA0 ζd

/-- Historical raw expression from Wentworth 2008, Remark 1.5.
The comparison interpreting this as a different normalized constant was
corrected in the addendum; this is NOT a production metric convention:
`a₀ = −24ζ'(−1) + 1 + 2·log(2π) − 2·log2`. -/
def boseA0 : ℝ := -24 * ζd + 1 + 2 * Real.log (2 * Real.pi) - 2 * Real.log 2

/-- Jorgenson's sign convention:
`a(0) = −24ζ'(−1) + 1 − 2·log2 − 2·log(2π)` (negation of the addendum's). -/
def jorgensonA0 : ℝ := -24 * ζd + 1 - 2 * Real.log 2 - 2 * Real.log (2 * Real.pi)

/-- Gillet–Soulé: `ã(0) = 24ζ'(−1) − 1` (addendum §4). -/
def gilletSouleA0 : ℝ := 24 * ζd - 1

/-- Gillet–Soulé: `ã(g) = (1−g)·ã(0)` (addendum §4). -/
def gilletSouleAg (g : ℕ) : ℝ := (1 - (g : ℝ)) * gilletSouleA0 ζd

/-- Addendum §2: `ε_{g,d} = (2π)^{g−1−d}`. -/
def epsGd (g d : ℕ) : ℝ := (2 * Real.pi) ^ ((g : ℝ) - 1 - (d : ℝ))

end ArithCoh.Archimedean.Wentworth
