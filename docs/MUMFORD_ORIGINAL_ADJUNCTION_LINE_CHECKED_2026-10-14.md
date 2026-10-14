# Original arithmetic adjunction line: checked constructed carrier

Focused acceptance finished 2026-10-14 at 21:09:14 UTC on `codex/mumford-branch`.

## Closed original construction

The unchanged original `ProjectiveCanonicalLineCore.lean` (SHA256 `6d42681e645dcc264dd576327b02275514d8d7354183884ac670fba603638d6a`) and `OriginalRelativeAdjunctionLineCore.lean` (SHA256 `778881cb4629d3c86bae7be8160a8c3b5fc0de19a083d66be0a7497a51340ff6`) now pass fresh focused checks.

They construct the original `omegaPN` from the genuine projective twist, prove its actual local rank-one frames, form the arithmetic conormal determinant and inverse/normal determinant lines from the actual conormal frame changes, and pull back the original ambient canonical twist along the actual embedding. Their actual sheaf tensor is precisely the original `omegaAdj C`. The theorem `omegaAdj_locallyRankOne C` is checked for that same sheaf.

This is a constructed invertible original adjunction candidate. It does not identify the sheaf with an intrinsic relative dualizing object, establish embedding independence, or prove the eventual Mumford or DRR isomorphism. Those comparisons remain open.

## Exact acceptance

The [ordinary audit](../Verification/MumfordOriginalAdjunctionLineAudit.lean) passed with six reports using only `propext`, `Classical.choice`, and `Quot.sound`. No desired line equality, local frame, tensor invertibility or native finite-H0 premise was introduced. Existing accepted conormal, inverse-determinant and tensor-line donors were reused; the shared Wentworth projective-coordinate/PNTwist chain was source/configuration/invocation/import-artifact qualified and reused, not recompiled.

The three-call round ended at 21:09:14 UTC, receipt SHA256 `7b69c0ae0747a0400b1e14742fc3f3200dc827689d9e14be24446805e097d3ab`, with exact binding SHA256 `394e69a5aec255ffbc5bf1588506528ccb5935283d56aadd910fc4e738556a9b`. Its 65-source closure reused 62 accepted families. Each target had genuine own-header setup/import qualification before the focused compiler call. This is not a whole-branch or CI result.

## Remaining gap 1 join

Next specialize the checked native Cartier-line H0 donor to the literal original `omegaLine` and `omegaSquaredSheaf` restrictions on the same divisor, then prove the original H0-to-chart P/T identifications, actual B-actions, localized finite/free carriers and balanced multiplication. The native omega specialization is currently uncompiled and excluded from this milestone. Intrinsic duality, embedding/presentation independence, norm-map descent, canonical Mumford-13 normalization and same-map metrics remain open.
