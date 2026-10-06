# All-prime iteration validation

Verified 2026-10-06T01:08:35.001482+00:00.

- Branch: `codex/parshin-ramification`; parent `51ffc8c3da8f555d017bbb03e5ecddc1abbdb56b`.
- Lean 4.28.0 and repository-pinned Mathlib v4.28.0.
- Full `lake build`: **passed, 8685 jobs**, exit 0, including the main umbrella and audit.
- **67 new theorem declarations** have matching kernel axiom receipts. Only
  `propext`, `Classical.choice`, and `Quot.sound` occur. The axiom gate passed.
- **13 new Lean files** scanned: no admitted proofs, declared axioms, or proof escapes.
- Both attachment copies match their originals byte for byte.
- Exact polynomial identities and elementary Hensel lifting are checked by Lean;
  the supplied Python script was read, not treated as a proof receipt or executed.
- Existing and new linter warnings remain; no build errors.

The standard geometry and analytic inputs, including the unconstructed proper
comparison model and boundary-pair identification, are detailed in
[ALL_PRIME.md](ALL_PRIME.md). This validates the conditional deduction layer.
No end-to-end construction or certified numerical model constant is claimed.

Full build log: `/Users/pencilbard/Documents/arithmetic-cohomology-all-prime-build.log`.
