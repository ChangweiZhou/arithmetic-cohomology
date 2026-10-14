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
