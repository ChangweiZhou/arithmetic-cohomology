module

public import RequestProject.Archimedean.WentworthConstants
public import RequestProject.Archimedean.M5DeltaDefect

/-!
# Wiring Wentworth's constants into the repo's normalization framework

Connects `WentworthConstants` (Deligne's `a(g)`, the bosonization constant
algebra) to the repo's archimedean side:

- The repo's `m5DeltaF` (decision A: archimedean norm defect of the Mumford
  isomorphism, `M5DeltaDefect.lean`) is **not modified** — decision A is frozen.
- The bridge "δ_F equals Faltings' δ" is the repo's named analytic input
  (Faltings 1984; Moret-Bailly 1989), recorded in `M5DeltaDefect.lean`'s
  docstring. Here it is restated as the explicit hypothesis `faltingsBridge`.
- Given the bridge and the bosonization identity, the repo's δ_F is *equal*
  to Wentworth's closed form in `a(g)` (`deltaF_via_wentworth`).

## Normalization agreement table (per the prior route analysis)

| Source | `a(0)` | Relation to addendum |
|---|---|---|
| Addendum (19) | `24ζ'(−1) − 1 + 2log2 + 2log(2π)` | reference (`deligneA0`) |
| Jorgenson Thm 6.3 | `−24ζ'(−1) + 1 − 2log2 − 2log(2π)` | negation (`jorgenson_neg_deligne`) |
| Wentworth 2008 Rm 1.5 (raw) | `−24ζ'(−1) + 1 + 2log(2π) − 2log2` | differs from Jorgenson by `4log(2π)` (`bose_a0_vs_jorgenson`) |
| Gillet–Soulé | `24ζ'(−1) − 1` | reconciled via `gillet_soule_reconciliation` |

There is no mathematical disagreement between the sources — only different
normalizations, now fully reconciled (addendum §4).
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

open ArithCoh.Archimedean

/-- Bridge hypothesis: the decision-A `δ_F` equals Faltings' `δ` invariant.
This is the repo's named analytic input (see `M5DeltaDefect.lean`); it is
restated here explicitly rather than proved. -/
def faltingsBridge (lam12 target : M5MetrizedLine) (μ_scalar : ℂ)
    (B : BosonizationData) : Prop :=
  m5DeltaF lam12 target μ_scalar = B.faltingsDelta

/-- The repo's `δ_F`, via the bridge and the bosonization identity, equals
Wentworth's closed form in Deligne's `a(g)`. Decision A is untouched: this
is a *consequence* of the bridge hypothesis, not a redefinition. -/
theorem deltaF_via_wentworth (ζd : ℝ) (lam12 target : M5MetrizedLine)
    (μ_scalar : ℂ) (B : BosonizationData)
    (hB : bosonizationAgIdentity B ζd)
    (hBridge : faltingsBridge lam12 target μ_scalar B) :
    m5DeltaF lam12 target μ_scalar
      = -deligneAg ζd B.g - 4 * ((B.g : ℝ) + 1) * Real.log (2 * Real.pi)
        - 6 * Real.log (B.thetaFactor * B.detImOmega) := by
  have hEq : m5DeltaF lam12 target μ_scalar = B.faltingsDelta := hBridge
  rw [hEq]
  exact faltings_delta_formula B ζd hB

end ArithCoh.Archimedean.Wentworth
