# K₄ pencil validation

Verified 2026-10-05T21:35:12.479694+00:00.

- Repository: `/Users/pencilbard/Documents/arithmetic-cohomology`.
- Delivery branch: `codex/parshin-ramification`.
- Parent before this iteration: `e7768190838c8b06e0718481b3d7f46b3cf09be1`.
- Toolchain: Lean 4.28.0; repository-pinned Mathlib v4.28.0.
- Full `lake build`: **passed, 8672 jobs**, exit 0, including the main umbrella and all audit modules.
- All **118 new theorem declarations** have matching kernel axiom receipts. Only `propext`, `Classical.choice` and `Quot.sound` occur; no additional axiom or missing receipt.
- The receipt file was extracted from the successful full build, preserving all entries and continuation lines. The separate JSON axiom gate passed.
- New source scan: **18 Lean files**, no forbidden proof escape or axiom declaration. Ordinary kernel-checked `decide` is used for six finite central-point checks; `native_decide` is absent.
- Existing and new style/unused-variable linter warnings remain. There are no build errors or admitted proofs.
- The three attachment copies match the originals byte for byte; see `K4_PENCIL_SOURCE_HASHES.json`.
- The attached Python script was read as source material. Its report is not a kernel proof receipt. Our generated integer Bézout and modular-reduction coefficients are checked by Lean identities, with the two generators preserved for reproducibility.
- `git diff --check`: passed before committing.

The standard geometry and exact-resultant-normalization limitations are listed
in [K4_PENCIL.md](K4_PENCIL.md). This validation certifies the explicit
conditional proof layer, not an end-to-end construction of arithmetic curves.
No final height or final discriminant lower bound is stored as an assumed field
in the main composition theorem. The paused universal attempt remains outside
the checkout and outside this iteration.

Full build log: `/Users/pencilbard/Documents/arithmetic-cohomology-k4-pencil-build.log`.
