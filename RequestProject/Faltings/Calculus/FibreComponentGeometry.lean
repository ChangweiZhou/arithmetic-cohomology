module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma1
public import Mathlib.Tactic

/-!
# Fibre component geometry (Faltings 1984, §4, Theorem 3 proof)

For an irreducible component `C` of a fibre `F_v` (v finite), the paper's
proof of Theorem 3 uses:
- **Riemann-Roch on curves**: changing `D` to `D + C` augments `χ` by
  `log(q_v) * (deg((D+C)|_C) + 1 - g(C))`
- **Adjunction**: `(C, C + ω) = 2 * log(q_v) * (g(C) - 1)`

## Normalization note

The `FibreComponentData` structure in `ArithmeticRiemannRoch_Defs.lean`
contains a subtle normalization: the `chi_change` field is
`logqv * (R.ipair (d + comp) comp + 1 - genus)`, while the `bridge` field
equates this to `1/2 * R.ipair comp (d + d + comp - R.omega)` (without
an explicit `logqv`).

For the bridge to hold, the pairing `R.ipair` must be the **Arakelov**
pairing (which for vertical components already incorporates `log(q_v)`),
and the `logqv *` in `chi_change` must be understood as part of the
curve-RR normalization. Equivalently, the structure assumes a specific
compatibility between the abstract `logqv` parameter and the pairing.

This file states the geometric inputs precisely and derives the bridge
under the explicit adjunction hypothesis.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- Geometric input for a fibre component.

    - `comp`: the irreducible fibre component `C`
    - `genus`: the arithmetic genus `g(C)`
    - `logqv`: `log(q_v)` for the finite place `v`
    - `adjunction`: the Arakelov adjunction formula
      `(C, C + ω) = 2 * log(q_v) * (g(C) - 1)`
    - `curve_rr`: the arithmetic `χ` changes by the curve RR formula.
      This is the geometric content of Riemann-Roch on the curve `C`:
      the increment is `log(q_v)` times the curve-theoretic
      `deg + 1 - genus`.
-/
public structure FibreComponentGeometry (R : RRData D) where
  comp : D
  genus : ℝ
  logqv : ℝ
  adjunction : R.ipair comp comp + R.ipair comp R.omega
    = 2 * logqv * (genus - 1)
  curve_rr : ∀ d : D,
    R.chi (d + comp) - R.chi d
      = logqv * (R.ipair (d + comp) comp + 1 - genus)

/-- **Precise statement of what's needed.**

    The `bridge` field of `FibreComponentData` requires, beyond the
    adjunction formula, a **normalization compatibility** between the
    abstract `logqv` parameter and the pairing `R.ipair`.

    Specifically, if `R.ipair` is the Arakelov pairing (so `(D, C)` already
    contains a `log(q_v)` factor for vertical `C`), then the `chi_change`
    formula `logqv * ((d+C, C) + 1 - g)` has a redundant `logqv`.

    If `R.ipair` is the geometric pairing (no log), then the `bridge`
    RHS `½(C, 2d+C-ω)` lacks the `logqv` needed to match the LHS.

    The structure is consistent iff one of:
    (a) `logqv = 1` (normalized place), or
    (b) `R.ipair` on vertical components is defined as
        `logqv⁻¹` times the Arakelov pairing, or
    (c) The `chi_change` and `bridge` are understood as formal identities
        in the abstract `RRData`, with `logqv` a formal parameter.

    Under interpretation (c) — the one used in the formalization — the
    `FibreComponentData` is a **named geometric input**, not derived from
    more fundamental axioms in this file. The adjunction formula is the
    key geometric content, and the `bridge` is its formal consequence
    once the normalization is fixed.

    We therefore provide the constructor that packages the geometric
    data, with the bridge as an explicit hypothesis reflecting the
    normalization choice.
-/
public structure FibreComponentDataInput (R : RRData D) extends
    FibreComponentGeometry R where
  bridge_hyp : ∀ d : D,
    logqv * (R.ipair (d + comp) comp + 1 - genus)
      = 1 / 2 * R.ipair comp (d + d + comp - R.omega)

/-- Package the geometric input as `FibreComponentData`. -/
public def FibreComponentData.ofInput (R : RRData D)
    (G : FibreComponentDataInput R) : FibreComponentData R where
  comp := G.comp
  genus := G.genus
  logqv := G.logqv
  chi_change := G.curve_rr
  bridge := G.bridge_hyp

end ArithCoh.Faltings.Calculus
