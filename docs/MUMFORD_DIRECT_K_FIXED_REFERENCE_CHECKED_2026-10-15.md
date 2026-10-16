# Direct K-generic maps and original fixed-reference lattices

This focused checked packet follows [the native field/H0 and fixed-reference publication](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/17b584c66fcf252232966239a50a0f51db32fb69). It adds the direct K-generic route to the same original P/T quotient references.

## Accepted endpoint

The literal integral H0-to-local-coefficient equivalences are extended directly to K by base change and tensor cancellation. The P/T maps retain the original field and module carriers. Their reference bases are the original quotient-data bases pulled back along these named maps, with the same Fin index and the original canBasis/reindex recipe.

For each of these exact named P/T bases, the determinant ideal of the canonical local lattice is the native R_v-span of the original omega or omega-squared divisor quotient ideal. There is no chosen comparison scalar, replacement basis or additional finiteness premise.

The generic construction separately proves its pure-tensor/coefficient-one formula, coefficient-change square, whole-lattice image equality and fixed-reference determinant-ideal equality. The actual P/T reference-lattice receiver uses those checked generic theorems. Its successful source explicitly recovers the integral Module R_v structure from the source tensor carrier of the accepted named generic map and supplies that existing structure to the helper. This resolves the elaboration boundary without altering a scalar action or increasing the heartbeat limit. The syntactic semiring-projection and proof-irrelevant HasExt spellings seen during diagnosis were not evidence of different mathematical structures.

## Exact checked owners and audits

- [IntegralGenericKBaseChangeCore](../RequestProject/Mumford/IntegralGenericKBaseChangeCore.lean) and [audit4](../Verification/MumfordIntegralGenericKBaseChangeAudit.lean): direct generic map and its generic coefficient formulas.
- [IntegralGenericKFixedReferenceLatticeCore](../RequestProject/Mumford/IntegralGenericKFixedReferenceLatticeCore.lean) and [audit2](../Verification/MumfordIntegralGenericKFixedReferenceLatticeAudit.lean): whole-lattice image and determinant ideal in the pulled-back fixed basis.
- [OriginalOmegaFixedReferenceGenericKMapsCore](../RequestProject/Mumford/OriginalOmegaFixedReferenceGenericKMapsCore.lean) and [audit4](../Verification/MumfordOriginalOmegaFixedReferenceGenericKMapsAudit.lean): actual named P/T direct K maps and unchanged-index reference bases.
- [OriginalOmegaGenericKReferenceLatticeCore](../RequestProject/Mumford/OriginalOmegaGenericKReferenceLatticeCore.lean) and [audit2 with full statements](../Verification/MumfordOriginalOmegaGenericKReferenceLatticeAudit.lean): the two exact original P/T determinant-ideal identities.

All four exact producers and all four ordinary audits passed their focused checks. The twelve named reports use only propext, Classical.choice and Quot.sound, or a subset. The final actual producer completed at 15:08:09 UTC and its audit at 15:08:23 UTC on 2026-10-15 under the original 180-second, 6500-MiB, single-thread and heartbeat limits. The unchanged source comment describing a conditional candidate is superseded by this exact source-bound successful check.

The recursive project closure has 117 sources: 113 match the preceding remote tree byte for byte, and four are the checked additions above. All 56 facets of the four accepted artifact families were rehashed with sources, configurations, successful terminals, logs and stderr. Only sources, ordinary audits and these notes are published; compiled artifacts and local diagnostic logs are excluded. This is not a whole-branch or CI build claim.

## Remaining comparison

The local multiplication and exterior norm were published at beaf6ac; the native field/H0/whole-lattice and original reference identities were published at 17b584c. This packet adds the direct K maps, their generic helpers and the successful actual P/T reference-lattice receiver.

The named actual coefficient-one/field-change wrapper candidates remain outside this packet. Their earlier failures are preserved and are not reclassified by the reference-lattice success. The full local multiplication/exterior-norm map still must be identified with the original determinant-ideal tensor/dual map, with both contravariant dual orientations, ranks, ordered indices and insertion normalization preserved. Atlas/refinement transport, cross-prime compatibility and integral global descent also remain open. No intrinsic global pairing, Mumford-13 section or metric endpoint is claimed.
