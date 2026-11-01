# Checked Muse integration: component normalization

2026-10-16. Scope: three focused Lean producers and one eight-declaration axiom audit. This is the first checked integration of the corrected normalization from [Muse commit 6d31183](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/6d31183ff29c18a0b27389517b6f6ff9ad9a2cfd) into `codex/faltings-branch`, based on parent `0c9c7a0f82fea34889f8cd1ebd12bc4975383302`.

## What is checked

The Arakelov intersection pairing already contains the finite-place logarithmic factor. The corrected component increment is

`(d + C, C) + logqv * (1 - genus)`.

Only the genus term receives the additional `logqv` factor. Given the symmetric bilinear pairing and the supplied adjunction identity, `fibre_bridge` proves

`(d + C, C) + logqv * (1 - genus) = (1 / 2) * (C, d + d + C - omega)`.

`FibreComponentData.ofInput` uses this theorem; no separate bridge hypothesis is required. The six supporting bilinearity/zero-defect declarations are checked as well. The three imported Muse sources differ only in their direct imports: broad tactic imports are narrowed and the required direct tactics are explicit. Statements and proof bodies are preserved.

All three producer invocations and the audit exited successfully on 2026-10-16, 16:21:43–16:22:04 UTC, using Lean 4.28.0 and mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Genuine own-header setup/import qualification and compiler-origin evidence were retained. All eight printed axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. See the [compact checked receipt](../../verification/faltings-muse-normalization-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-muse-normalization-20261016/MuseNormalizationAudit.log).

## Remaining mathematical boundary

`FibreComponentGeometry.curve_rr` and `.adjunction` remain supplied hypotheses. This packet proves the corrected algebraic normalization bridge; it does not establish those geometric identities, identify this abstract package with the original component's arithmetic Euler characteristic/intersection data, or complete arithmetic Riemann–Roch.

The actual original reduced component, its immersion/kernel and proper intrinsic-residue-field geometry already exist in the checked branch. The Main all-degree projective finite-module cohomology endpoint is also already checked. Those results are retained, not described as missing constructions. Attaching the actual original-component cohomology and literal residue-field scalar tower, certifying proper-component finite H0/H1, and the cycle-length/residue-degree, native insertion/exact-row, Euler, adjunction/intersection, metric/determinant and final RR joins remain outside this packet. Component H1 and the intrinsic constants-field degree must be retained.

Acceptance is limited to the exact sources and declarations in the receipt. No aggregate facade, whole-branch build or CI acceptance is claimed, and the later Muse cohomology-transport/residue-scalar modules are not included here.

## Provenance clarifications

The checked audit source is preserved byte-for-byte, including its obsolete preparation-time comment `SOURCE-ONLY AUDIT; not executed.` The successful execution and eight reports recorded here supersede that comment. Likewise, the source comment describing the old normalization as inconsistent unless `logqv = 1` is too strong in degenerate cases: the unwanted consequence was `(logqv - 1) * (d, C) = 0` for every `d`. The checked corrected bridge removes that unwanted constraint.
