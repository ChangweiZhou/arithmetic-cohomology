# Complete atlas validation

Verified 2026-10-06T02:39:34.739590+00:00.

- Branch: `codex/parshin-ramification`; parent `b7557ac`.
- Toolchain: Lean 4.28.0, repository-pinned Mathlib v4.28.0.
- Full `lake build`: **passed, 8703 jobs**, exit 0, including the main entry
  point and all audits.
- **110 new theorem declarations and two proof-producing definitions** have
  matching kernel axiom receipts. The 112-declaration axiom gate passed.
  Only `propext`, `Classical.choice`, and `Quot.sound` occur.
- **18 new Lean files** scanned: no admitted proofs, declared axioms,
  native proof shortcuts or other forbidden proof escapes.
- The supplied manuscript copy matches the original byte for byte.
- The portable standard-library Sturm generator was run in an independent
  temporary directory. Both the resulting certificate JSON and `Sturm.lean`
  match the repository copies byte for byte.
- Existing and new style/unused-variable warnings remain. No build errors.
- `git diff --check`: passed.

The geometric, metric-extension, general Sturm counting and Roth theorems,
plus the actual cofinal approximation-sequence realization, remain explicit
standard inputs as detailed in [COMPLETE_ATLAS.md](COMPLETE_ATLAS.md).
The audit is not a claim that theorem hypotheses have been discharged for
internally constructed arithmetic curves. The exact endpoint additive bound
is not claimed.

Full build log: `/Users/pencilbard/Documents/arithmetic-cohomology-atlas-build.log`.
