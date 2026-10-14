# Original source conormal, restriction and affine kernel: checked

Focused checks finished 2026-10-14 at 20:06:57 UTC on `codex/mumford-branch`.

Four unchanged original producers are freshly accepted:
- `RelativeCanonical/AffineSourceConormal.lean`, SHA256 `04c7cf8778aec5057eb61f77cb77f84622b96a1b3d77a53cce0db53c13f8e660`: conormal sheaf comparison for the actual surjective source-ring map.
- `ClosedImmersion/RestrictionPushforward.lean`, SHA256 `410a1f982b0f02b0d1261a00079e8ad25638f52af3b1a1ebe292b37c7261fa71`: actual direct-image/open-restriction and isomorphism-square compatibility.
- `ClosedImmersion/AffineBaseChange.lean`, SHA256 `41183b8a218b9c7d063a298411abc217b0a09e0c1cf5114dadf47625a34486b4`: actual direct-image comparison on canonical affine Spec charts.
- `TwistGeneration/AffineKernels.lean`, SHA256 `e1994859a312d64931b202130790df296f6a7774e23b356038529d203acd8a37`: actual affine module-sheaf kernel comparison, quasicoherence and finite presentation under the stated Noetherian hypotheses.

The [source/restriction audit](../Verification/MumfordSourceConormalRestrictionAudit.lean) and [affine chart/kernel audit](../Verification/MumfordAffineBaseChangeKernelAudit.lean) passed; all eight reports use only `propext`, `Classical.choice`, and `Quot.sound`.

The first three-call round ended at 20:02:40 UTC, receipt SHA256 `a9d550b7000d1517b295f92e243946c174c65bec606dbded99d1cbeccf06175e`; the second ended at 20:06:57 UTC, receipt SHA256 `18b9f5de4d1094efa6a32041c73e7b945f2cc7486797e79379ce2406cc1570e7`. Genuine own-header metadata and exact source/artifact qualification were used throughout. Only existing donor proofs were reused; no desired conormal comparison or quasicoherence conclusion was assumed.

These close further prerequisites of gap 1 in the [current register](MUMFORD_REMAINING_GAPS_CURRENT.md). Actual global kernel and closed-immersion pushforward quasicoherence, the original global-conormal-to-chart comparison and arithmetic conormal frame, then original adjunction and omega/omega-square P/T receiving specialization remain open. Affine kernel quasicoherence alone is not the whole global conormal theorem. No whole-branch or final Mumford result is asserted.
