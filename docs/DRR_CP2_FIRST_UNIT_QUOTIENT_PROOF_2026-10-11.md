# DRR CP2: first unverified equation-unit stage simplified

**2026-10-11 | codex/drr-branch | Lean 4.28 kernel compilation pending**

The existing `PrincipalConormalFrame` source and its dependencies have successful
historical Lean 4.28 receipts whose SHA256 source/config hashes were matched to the
present branch by `verify_drr_cp2_receipt_frontier.py`. The first *new* module,
`PrincipalConormalUnit`, is not yet kernel-checked.

## Concrete source change

Promote the exact normalized Cartier conormal identity

    toCotangent (u • equationElement f)
      = (Ideal.Quotient.mk (EquationIdeal f) u) • equationClass f

from a duplicate proof in the later `PrincipalConormalNormalDualUnit` to the
first-stage `PrincipalConormalUnit.unitEquationClass_quotient`. Derive it using
the **already kernel-checked** original theorem
`PrincipalConormalFrame.generatorMap_mk` on the actual conormal module
`I.Cotangent = I/I²`; the identity
`generatorMap f a = a • equationClass f` is definitionally the
checked generatorMap construction.

The later `PrincipalConormalNormalDualUnit.unitEquationClass_quotient` is retained
with the same public name and statement, but now simply delegates to this
first-stage lemma, avoiding duplicated unfolding and tactic fragility. The
new source's `#print axioms` audit has been updated.

This is NOT another layer of abstract Mumford/Deligne assumptions. It only
normalizes an original unit equation class against the actual quotient-ring
scalar and reduces the first unverified dependency boundary.

## Verification and immediate next step

- The existing exact Laurent-unit principal conormal test was re-executed:
  **10,000 cases passed**. This tests the algebra but is not a Lean proof.
- Pinned Mathlib and existing checked `generatorMap_mk` signatures were
  inspected. The modified Lean source has no `sorry`, `admit`, or new axiom.
- No Lean/Lake executable or Mathlib .olean cache was available in this session,
  so **the new lemma and its dependent alias remain UNCOMPILED**.
- No GitHub Actions minutes were consumed.

On a Lean-enabled compatible checkout, first run:

    python3 scripts/verify_drr_cp2.py --stage RequestProject.Mumford.PrincipalConormalUnit --timeout 300
    lake env lean RequestProject/Mumford/PrincipalConormalUnitAudit.lean

Only after this first stage compiles should the next dependency
`PrincipalConormalNormalDualUnit` be audited, followed by the remaining
plane-adjunction chain. Global étale gluing, the original canonical Mumford
generic section, local discriminant orders and Quillen/Deligne metric
normalization are all still open.
