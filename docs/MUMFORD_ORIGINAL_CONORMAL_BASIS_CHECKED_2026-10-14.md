# Original regular-sequence conormal basis: focused checks

Checked 2026-10-14, final audit at 19:38:58 UTC, on `codex/mumford-branch`.

Four existing original producers passed fresh focused checks without source edits:

- `RelativeCanonical/RegularRelations.lean`: the coefficient-relation theorem for a regular equation family.
- `RelativeCanonical/ConormalBasis.lean`: linear independence and the actual quotient conormal basis.
- `RelativeCanonical/RegularSequenceBridge.lean`: the bridge from the actual Mathlib weakly regular sequence.
- `RelativeCanonical/ListConormalBasis.lean`: the basis of the genuine `(Ideal.ofList rs).Cotangent` indexed by `Fin rs.length`.

The two ordinary audits, [prefix audit](../Verification/MumfordConormalBasisPrefixAudit.lean) and [list audit](../Verification/MumfordListConormalBasisAudit.lean), passed. All five reports use only `propext`, `Classical.choice`, and `Quot.sound`. No conormal-basis premise, alternate regularity model, or replacement omega carrier was added.

## Exact sources and validation

Producer SHA256 values, in the order above:

- `b5a8905047ecb7930f23ce8a4802cc8cf8ebd90352958c4fa7e54bf4c52deaff`
- `00a506a728286cda1d1d552456d0650ba70ba23095c3fff4b5fed1cc588fb8cd`
- `b5eaba5ba7dd4a64b2b39d0dff52f2a2c605b2a1fdbac0ca86128caf0e54d00f`
- `232a102b191a8bb2a680f97d24980f2c08e238d66c2ee1f538e0eaf09ace2a00`

The first three-call receipt ended at 19:32:09 UTC, SHA256 `b740610f1c839796db562f6335047bd54175285f4754c43c74c568568ffef8ea`. The second ended at 19:38:58 UTC, SHA256 `b570c6efc9c4d4c41eea4140a534b805acfd5b71763e675cd629877cdd6bc0f3`. Each producer used genuine own-header metadata and qualified imports. This is narrow acceptance, not a whole-branch build.

## Remaining original-object join

This closes the regular-sequence conormal algebra prerequisite of item 1 in the [current gap register](MUMFORD_REMAINING_GAPS_CURRENT.md). The next receiving step is the actual regular-immersion chart conormal basis and sheaf frame, followed by the original arithmetic adjunction carrier `omegaAdj` and omega/omega-square native H0 P/T specialization. The checked native finite-H0, original Cartier algebra and affine chart donors remain available and are not reopened. Later norm-map, atlas, global descent, intrinsic pairing, Mumford-13 and metric obligations remain open.

## Actual regular-immersion chart receiver, checked 19:45:57 UTC

The unchanged original `RegularImmersionConormalChartsCore.lean` (SHA256 `dc77d162a0abf1e074d1fcc1422db4881375910cbfa3236e10e2859d191f63d9`) and `ConormalChartFrameCore.lean` (SHA256 `3cccded11335ee398599ead2da9ee88b4f071b7d4a1851ae05e89b79c7c58a55`) now also pass fresh focused checks. They construct the basis of the actual chart kernel conormal, its free-module result, and `conormalSheafFreeIso` for the actual transported conormal sheaf.

The [ordinary chart-frame audit](../Verification/MumfordConormalChartFrameAudit.lean) prints those three declarations and passes with only the standard axioms. The three-call terminal receipt ended at 19:45:57 UTC, SHA256 `07ebd595b7b29c84efdad57da0366bceb2539dda5fefe56720087947e6df2d33`; its exact closure reuses nine accepted donor families. No basis or desired sheaf-frame equality is assumed.

This supersedes the chart-conormal/sheaf-frame pending status above. The original global-conormal-to-chart comparison and arithmetic conormal frame, the original adjunction line and omega/omega-square P/T join still remain open. No global duality, whole-branch, or final Mumford claim follows from this focused checkpoint.
