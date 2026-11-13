# Checked point-twisted residue normalization

Date: 2026-10-17. The corrected producer completed at 15:43 UTC; its exact
eight-declaration audit completed at 15:45 UTC, with final postchecks completed
at 15:46 UTC. This is a focused conditional-interface correction.

Parent: `227ab6e934243387031fb3bea09e4855805d6548`, existing `codex/faltings-branch`.

## Corrected mathematical statement

Faltings's residue normalization concerns the point-twisted fibre
`(omega tensor O(P))|P`, as in the original paper's printed p.392 and the
horizontal Riemann–Roch step on p.406. The preceding interface instead
normalized `omega|P`. The correction changes the supplied normalization to
`fibScale (S.omega + P) P = 1` for points P.

From the supplied divisor-additive Green pairing and its fibre-scale
identification, the checked consequences are:

- `fibScale S.omega P * fibScale P P = 1`;
- `greenPair (S.omega + P) P = 0`;
- `greenPair S.omega P + greenPair P P = 0`;
- `greenPair P P = -greenPair S.omega P`.

Neither individual pairing term is forced to vanish. The false untwisted
normalization and its old projection names are replaced, rather than retained
as compatibility theorems. Self-pairing here is a formal residue/frame term;
this does not evaluate an unregularized singular Green function on the diagonal.

## Exact checked scope and historical comment

The published producer is byte-for-byte the compiled source, SHA-256
`cb712524432b7b3d274b4b13449eaeb79bb873a2e85562e0ec82555d0a5b6599`.
Its comment `SOURCE-REVIEW CANDIDATE, NOT COMPILED (2026-10-17)` records the
earlier preparation state. It is deliberately retained to preserve exact
checked bytes. The later executions and source-bound receipt establish the
focused compilation status reported here; that comment is not the current
status of these exact bytes.

The focused audit source is also unchanged from execution, SHA-256
`d4e413f01726b74bc19e96ceb6b9cd52c9dbcf4cee74a8e2d9ff62c37d8de870`.
All eight declarations report only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` appears. Producer setup, producer compilation,
audit setup and audit execution all exited zero. Both compiler stderr streams
were empty. Setup replayed unused-variable/unused-section-variable linter
warnings; those warnings were not suppressed.

The existing broader `Verification/MuseMetricNormalizationGateAudit.lean`
is updated only for the replacement residue declaration names and an explicit
**UNCOMPILED COMPATIBILITY UPDATE; NOT EXECUTED** label. It was not rerun.
The historical broader-audit output remains historical evidence for its older
source version; it does not certify the updated broader audit.

The seven staged project dependency sources already match their blobs on the
recorded parent. No dependency source, compiled artifact, private control,
failed candidate or broad cache is copied into this publication. Artifact
hashes in the receipt are provenance only; the artifacts are not distributed.

## Remaining mathematical obligations

`CanonicalGreenData`, `ResidueNormData`, `FaltingsTheorem1Complete` and
`DetLineComparison` remain supplied conditional interfaces. In particular,
this correction does not construct the actual residue map on the original
curve, its isometry, the canonical Green/Bergman metric or measure, a genuine
self-intersection/frame realization, or the original point-insertion
determinant comparison. The determinant-realization and archimedean-norm
statements remain projections of supplied data. Arithmetic Riemann–Roch and
the terminal Faltings theorems remain open; no whole-branch build or CI pass
is claimed.

The [hostile-bisection memo](../FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md)
is unchanged. The [active gap ledger](../FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md)
receives a dated prefix; all previous ledger bytes are preserved as history.
The earlier metric checkpoint is superseded only for the corrected residue
statement and its named consequences.

See the [compact checked receipt](../../verification/faltings-point-twisted-residue-20261017/CHECKED_RECEIPT.json)
and [complete eight-name audit output](../../verification/faltings-point-twisted-residue-20261017/DetCohomologyGeometricResidueAudit.log).
