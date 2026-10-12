# DRR CP2 — direct repair to original conormal-frame proof

**Date:** 2026-10-11. **Branch:** `codex/drr-branch`.
**Status:** deterministic source-level correction; Lean kernel compilation still pending.

## Incorrect proof step

In `PlaneSeparateAdjunctionTransport.lean`,
`conormalTransport_equationClass` asserts equality **in** the actual
cotangent/conormal module `(EquationIdeal F).Cotangent`:

    conormalTransport R F w hF (equationClass (wF))
      = rescaledEquationClass R F w

The old proof began:

    apply (conormalFrame F hF).injective

However `conormalFrame F hF` has source `A/(F)` and target
`(EquationIdeal F).Cotangent`. Its injectivity proves equality of
SOURCE ring elements from equality of their conormal images; it cannot
be directly applied to a target equality of conormal elements. This is
a concrete type-directed proof-script mismatch, not a mathematical gap
in the equality.

## Repair

Remove that incorrect application. The existing proof's remaining
calculation already establishes the equality directly:

1. Unfold the original `conormalTransport` and rewrite using the
   existing `rescaledEquationClass_eq`.
2. `conormalFrame_one` and `symm_apply_apply` identify the new
   generator's original conormal-frame coordinate with `1`.
3. `quotientIdentification` sends `1` to `1`, leaving the actual
   quotient unit as the coefficient.
4. The existing `LinearEquiv.map_smul` for `conormalFrame F hF`
   gives `frame(u) = u • frame(1)`, precisely the required equality
   in the *original* conormal module.

No new hypothesis, axiom, abstract line, or alternate isomorphism was
introduced. Neighboring uses of `inputFrame.injective`,
`determinantFrame.injective`, and `residueEquiv.injective` in the
recent plane sources were checked for the same direction error and
operate on their respective source modules as intended.

## Verification boundaries

- Three **independent exact regression scripts** run locally:
  30,000 rational dual-number full-tensor inverse cases (plus 608
  finite-field cases), 20,000 full-tensor/additivity cases, and
  12,000 separate-plane-adjunction cases. Passed.
- The repository's earlier kernel receipts for
  `PlaneSmoothResidue`, `PrincipalConormalFrame`, and
  `PlaneAdjunctionIsomorphism` report successful focused Lean builds
  and standard axioms, but these receipts refer to **earlier source
  snapshots**. This new patch and the later CP2 imports have not
  been typechecked.
- No Lean/Lake executable or pinned Mathlib build cache exists in this
  container, and direct connection to the Lean release host failed
  during this iteration. No GitHub Actions job was started.

**Next step in a Lean-enabled checkout:** run the fail-fast plane family
and repair its first concrete error before resuming any larger proof:

    python3 scripts/verify_drr_cp2.py --family plane --timeout 300

Until that passes, general étale descent, global Mumford comparison,
Quillen/Deligne metrics and the arithmetic-degree identity remain open.
