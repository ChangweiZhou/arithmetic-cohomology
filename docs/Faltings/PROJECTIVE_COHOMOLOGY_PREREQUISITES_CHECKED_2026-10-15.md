# Checked projective cohomology prerequisites

This packet checks three reusable parts of the genuine projective finite-cohomology construction. It does not yet revalidate that full endpoint or attach finite H0/H1 to the original proper component.

## Exact results

1. **Actual derived comparison and dimension bound.** For a quasicoherent module on the canonical projective space, the standard-cover Čech class map is surjective and has the expected coboundary kernel. Exactness therefore gives genuine derived-cohomology vanishing. A cochain above the number of coordinate charts must be zero, so cohomology vanishes above projective dimension, including dimension zero. The canonical base-linear version uses the existing structure-map action.
2. **Actual common twist maps.** Compatible coefficient tuples give genuine sheaf maps from the canonical negative PNTwist. Their chart-frame values are the original sections. Existing denominator clearing supplies every sufficiently large twist for one section; a finite supremum supplies one common degree for a finite family. Generation, termination and cohomology finiteness are not hypotheses.
3. **Literal section/localization geometry.** Canonical PNTwist sections are linearly identified with the actual homogeneous-localization modules under the action induced by awayToSection. Arbitrary product-open sections commute with further geometric restriction. Coordinate-frame independence is proved in the same localization. The general section owner is reused directly, avoiding unused pair/triple wrappers and the broad P1 comparison facade.

## Evidence and exact dependency provenance

Seven new producers and three audits passed, covering thirty-three named declarations with only propext, Classical.choice and Quot.sound. The limits remain Lean 4.28.0, Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, 180 seconds, 6500 MiB and one thread per compiler call. Every stage used its actual own-header import metadata and retained predecessor receipts. No whole-branch or CI acceptance is claimed.

The comparison cut reuses the already checked affine localization, injective/flasque Čech, Ext-resolution and derived-comparison owners. The exact transfer validated 51 families: 34 new receiving families and 17 byte-identical retained families. It added 476 exact artifact links locally, preserved 238 retained links, checked original compiler/source/config/import provenance, and performed no proof calls. Compiled artifacts are excluded from publication. Thirty of those accepted source files are absent from the receiving parent and are included here; four transferred source files and every other identical dependency already match the parent and are omitted from the payload.

The [compact receipt](verification/PROJECTIVE_COHOMOLOGY_PREREQUISITES_RECEIPT_2026-10-15.json) binds all new successful stages, the thirty exact donor source/terminal records, the complete source closure and transfer hashes. [Log evidence](verification/PROJECTIVE_COHOMOLOGY_PREREQUISITES_SUCCESS_LOGS_2026-10-15.txt) includes full audit outputs and labeled successful producer excerpts with original line numbers and full-log hashes. Historical failed attempts remain preserved locally and are not relabeled successes.

## Remaining work

The historical projective_fp_sheaf_cohomology_finite proof genuinely constructs its finite partial resolutions and uses the twist calculation. The current historical closure comparison finds 19 changed ancestors among 151 source files; the endpoint source itself retains its historical accepted hash. That historical receipt is not treated as acceptance of the currently changed full closure. This packet recovers only the explicit prerequisites listed above.

The Laurent/twist-cohomology calculation and constructed finite-resolution chain still need current-source/artifact recovery. The original proper component then needs its actual finite H0/H1 attachment with the literal residue-field action. Cycle lengths and residue degrees, the intrinsic constants-field factor and the exact Euler/Picard comparison remain separate. H1 is not assumed zero, and neither component RR nor arithmetic RR is claimed.

The held insertion/TwistTensorCore dependency is absent. No unfinished source candidate, secret, compiled artifact or unrelated protected source is included. Historical U lines and all existing ledger sections are unchanged.

## New checked source and audit hashes

| Source or audit | SHA256 |
| --- | --- |
| [QuasicoherentCechComparisonCore.lean](../../RequestProject/ProjectiveFiniteness/QuasicoherentCechComparisonCore.lean) | `f4400add17d0646da738f4d45c03ca75ac2a5409c15bdbc33c63a02ed78bed9e` |
| [QuasicoherentDimensionCore.lean](../../RequestProject/ProjectiveFiniteness/QuasicoherentDimensionCore.lean) | `4f80b8a693483ddca02ca7bcf5d641ddff5b3c6f686fe696c9c114168c661abb` |
| [PNTwistFurtherRestrictionCore.lean](../../RequestProject/ProjectiveTwists/PNTwistFurtherRestrictionCore.lean) | `4162a22c35cdc31a3752d460438a65455a8e08f7ddc837780e35b2d408f1b64e` |
| [PNTwistSectionsCore.lean](../../RequestProject/ProjectiveTwists/PNTwistSectionsCore.lean) | `53d864cc5407e9937fdeaf3621af3ef5e5f240632ed64e1ec404990ff195ea0b` |
| [CanonicalTwistMapCore.lean](../../RequestProject/TwistGeneration/CanonicalTwistMapCore.lean) | `5b6dd56c6056584a75e871d136c8d04435652d4ccfb10ee74160be41258c8153` |
| [CommonTwistMapsCore.lean](../../RequestProject/TwistGeneration/CommonTwistMapsCore.lean) | `63a79aecc0c1a4bd9f2f44fb7baeef8e5fbbcb93495155678a54b488f7e7881d` |
| [ProjectiveTwistExtensionCore.lean](../../RequestProject/TwistGeneration/ProjectiveTwistExtensionCore.lean) | `83665ccda35dfdccd79327edf61e29fdf33f0d5487c013b6b7380f9558964c15` |
| [FaltingsCanonicalCommonTwistMapsGateAudit.lean](../../Verification/FaltingsCanonicalCommonTwistMapsGateAudit.lean) | `177afc7e8843f98637418ce12210046e78d92d1a252a06550495116a5195dab6` |
| [FaltingsProjectiveQuasicoherentDimensionGateAudit.lean](../../Verification/FaltingsProjectiveQuasicoherentDimensionGateAudit.lean) | `f6769af5cabbc9e111e961c3cdbe98c0b3cf4cdc68c2183f2c1d9fefaf34df40` |
| [FaltingsProjectiveTwistSectionLocalizationGateAudit.lean](../../Verification/FaltingsProjectiveTwistSectionLocalizationGateAudit.lean) | `db9440359cae25ba56d98dd75584429c3c860244f997e6b714ba593676e45b59` |

Receiving parent: [f239edec99cec42661e70161051d8207a429b9e0](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/f239edec99cec42661e70161051d8207a429b9e0), tree `2107981f638ff93649eeaa55617778a1303f4d32`. The 44-path packet contains seven new producers, thirty missing accepted donor sources, three audits, this note, the bounded gap update and two compact evidence files.
