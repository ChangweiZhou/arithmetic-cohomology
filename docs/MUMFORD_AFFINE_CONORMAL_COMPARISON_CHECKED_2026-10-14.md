# Original affine pullback and conormal comparison: checked

Focused checks finished 2026-10-14 at 19:56:29 UTC on `codex/mumford-branch`.

Four unchanged original producers are freshly accepted:
- `ClosedImmersion/AffinePushforward.lean`, SHA256 `868a366bd6aed182a8ccb6e9adfe093fe2711d02b0cc3b52af88122e3c94f663`: actual pushforward global sections and restriction of scalars.
- `RelativeCanonical/AffinePullback.lean`, SHA256 `2065f80c725f3f23e64fc16b6b98e6bb014f2abd930fb5c70d7b5be76ea4cc52`: natural section comparison and actual tilde pullback/extension of scalars.
- `RelativeCanonical/ConormalBaseChange.lean`, SHA256 `1a8a067195011668396736b741ad277d1d1870344ab5ecc0f0374e0382516c8a`: genuine quotient-tensor conormal equivalence, also linear over the quotient ring.
- `RelativeCanonical/AffineConormalComparison.lean`, SHA256 `b9374e4c5a8ea12ea2822d6d8eb5507709cb10b91558d2662391a281928543c4`: the actual pullback of the tilde ideal to Spec(B/I) is the tilde conormal module.

The [affine pullback audit](../Verification/MumfordConormalAffinePullbackAudit.lean) and [conormal comparison audit](../Verification/MumfordAffineConormalComparisonAudit.lean) both passed. All six reports use only `propext`, `Classical.choice`, and `Quot.sound`. No comparison is assumed as a premise.

The first three-call round ended at 19:52:31 UTC, receipt SHA256 `8e1ea7d6bffd8de5c703948ef57155fcfe1106ec639f5c7cb930abbe56799694`; the second ended at 19:56:29 UTC, receipt SHA256 `d5a48452426d587886adfeaace7fd95e8b763beee43b8ae2ce4e9ff504086693`. All targets used genuine own-header metadata and qualified imported artifacts. Five existing DRR affine donors were source/configuration/invocation/import-qualified and reused rather than recompiled.

These close additional prerequisites of gap 1 in the [current register](MUMFORD_REMAINING_GAPS_CURRENT.md). The next joins remain the comparison for the actual surjective source ring, the global-conormal-to-chart comparison and arithmetic conormal frame, then the original adjunction line and omega/omega-square P/T specialization. The native finite-H0 and chart conormal results remain checked. No whole-branch, global duality, global Mumford or metric endpoint is claimed.
