# S6: canonical integral Serre map and geometric naturality

2026-10-05 UTC. Extends `dd025a311cbf5a9c7b27cab98284f6dd60f75849`.

**Full S6 remains OPEN.** The actual canonical P¹/O(n) normalization and its two final named closures are still required. This checkpoint supplies the checked canonical integral endpoint, geometric line-morphism naturality, and model/cover realization at the fixed chosen embedding.

## Checked scope

- `SERRE_lambda` is the actual integral determinant-line isomorphism induced by the original geometric residue trace. It is definitionally the previously checked `SERRE_lambda_chosen`.
- `arithmeticSerreGeometricModelTrace_naturality` and `arithmeticSerreGeometricModelInverse_naturality` establish the geometric trace/inverse squares for all original line-sheaf morphisms. The proof passes through the original inverse-line map and evaluation, common twist resolutions, actual Čech maps and finite-model lifts. It does not assume the desired trace square.
- `SERRE_lambda_naturality` proves determinant-line naturality for line-sheaf isomorphisms. `SERRE_lambda_models_naturality` retains the corresponding finite-model/coordinate family statement. The determinant-line equivalence claim is restricted to isomorphisms; the preceding geometric trace/inverse naturality covers all morphisms.
- `SERRE_lambda_eq_recomputed_geometric` identifies the official map with the independently recomputed geometric determinant. `SERRE_lambda_eq_model_family` and `SERRE_lambda_eq_cover_family` identify the chosen-model and anchor-cover specializations exactly, without scalar renormalization.
- The `SERRE_lambda_models_*` and `SERRE_lambda_covers_*` endpoints retain the original geometric comparison, source/target finite-model and affine-cover coherence statements. Supplied finite differentials are retained.
- `SERRE_lambda_inverse_evaluation` is the original inverse-line sheaf-tensor evaluation compatibility. It is not a Serre involution theorem.

All statements retain the fixed embedding and original geometric construction. No S7 embedding independence is claimed. The preceding integral determinant composition, dual-sign/identity and S5C Picard-class regressions, and geometric trace/codifferent checkpoint remain preserved at their recorded revisions.

## Exact focused verification

This tranche adds 74 implementation modules and one canonical audit module. No existing source is changed. They are exactly the unpublished sources needed by the accepted canonical audit's recursive input closure relative to the parent checkpoint. All 75 source/receipt/log tuples have successful terminal guarded focused receipts, matching current source, recursive project/configuration input digest and emitted artifact hashes. Artifact hashes are recorded; compiled binaries are not part of this checkpoint.

The canonical audit closure contains 541 Lean sources and three unchanged configuration/toolchain files. Every unchanged input is byte-identical to a blob already in the parent tree. No unaccepted P¹ drafts or diagnostic-only source leaves are included.

`ArithmeticSerreCanonicalAudit.lean` checks full types and prints exactly 15 named axiom closures. Each closure is exactly `propext`, `Classical.choice`, and `Quot.sound`. The accepted canonical check completed at 21:05:10 UTC; its named audit completed at 21:09:22 UTC on 2026-10-05. [The exact verification manifest](../verification/S6_CANONICAL_CHECKPOINT_2026-10-05.json) binds source, recursive input, emitted artifact, receipt and log hashes and lists every audited declaration. Accepted run receipts are published byte-for-byte at their standard per-module receipt paths, with the original run identity recorded in the manifest.

This is a focused checked checkpoint. No new compiler or audit run was performed while preparing this publication. No fresh full-repository build is claimed. The earlier PR description recorded an 8628-job Lean 4.28.0 `lake build` for its historical checkpoint through `b2bf2ef0cf9713f88bcd861da59aa004baee89a3`; that evidence remains historical and is not validation of this checkpoint's full repository.

## Remaining S6 gate

Finish and check the actual canonical P¹/O(n) normalization for every integer n, including n = −1, and its two final named closures. Retain the required identity/sign, X0 and torsion regressions. Full S6 remains open until this gate is accepted.

The PR remains draft and unmerged. No post-S6 successor work, S7, CUBE/MUM takeover, Stage-1-P or arithmetic BMY is included.
