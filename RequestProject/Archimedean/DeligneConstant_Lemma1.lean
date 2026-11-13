module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Deligne constant — Lemma 1: Wentworth formulas (verbatim mirrors)

Verbatim copies of the Wentworth stream's formulas from
`RequestProject/Archimedean/WentworthConstants.lean` (`deligneA0`,
`deligneAg`, `jorgensonA0`, `jorgenson_neg_deligne`), plus Jorgenson's
`a(g) = (1−g)·a(0)`. See `DeligneConstant.lean` for the full context and
the reason for verbatim restatement (module-system visibility barriers).
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstant

variable (ζd : ℝ)

/-- Addendum, equation (19): `a(0) = 24ζ'(−1) − 1 + 2·log2 + 2·log(2π)`.
Verbatim from `Wentworth.deligneA0`. -/
@[expose] public def wentworthDeligneA0 : ℝ :=
  24 * ζd - 1 + 2 * Real.log 2 + 2 * Real.log (2 * Real.pi)

/-- Addendum, equation (19): `a(g) = (1−g)·a(0)`.
Verbatim from `Wentworth.deligneAg`. -/
@[expose] public def wentworthDeligneAg (g : ℕ) : ℝ :=
  (1 - (g : ℝ)) * wentworthDeligneA0 ζd

/-- Jorgenson's sign convention:
`a(0) = −24ζ'(−1) + 1 − 2·log2 − 2·log(2π)`.
Verbatim from `Wentworth.jorgensonA0`. -/
@[expose] public def wentworthJorgensonA0 : ℝ :=
  -24 * ζd + 1 - 2 * Real.log 2 - 2 * Real.log (2 * Real.pi)

/-- Jorgenson's `a(0)` is the negation of the addendum's
(`Wentworth.jorgenson_neg_deligne`, proved here from the formulas). -/
public theorem wentworthJorgensonNegDeligne :
    wentworthJorgensonA0 ζd = -wentworthDeligneA0 ζd := by
  unfold wentworthJorgensonA0 wentworthDeligneA0; ring

/-- The addendum's `a(g)` factors as `(1−g)·a(0)` (definitional). -/
public theorem wentworthDeligneAg_eq (g : ℕ) :
    wentworthDeligneAg ζd g = (1 - (g : ℝ)) * wentworthDeligneA0 ζd := rfl

/-- Jorgenson's Deligne constant with the paper's sign convention:
`a(g) = (1−g)·a(0)`. -/
@[expose] public def jorgensonAg (g : ℕ) : ℝ :=
  (1 - (g : ℝ)) * wentworthJorgensonA0 ζd

end ArithCoh.Archimedean.DeligneConstant
