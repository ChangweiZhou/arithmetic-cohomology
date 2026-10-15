# Original native generic transport and fixed determinant references

This packet records focused successful checks completed on 2026-10-15. It follows [the localized multiplication and exterior-norm publication](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/beaf6ac07b32734e51cc052b9211b986dc43f442).

## Exact accepted endpoint

For the original height-one localization R_v of the ring of integers and its fraction field F_v, the packet constructs the canonical comparison F_v → K and verifies its native coefficient action, its base-ring normalization and the corresponding algebra equivalence. The scalar action is explicit; no equality between competing algebra instances is assumed.

The actual generic B/P/T comparisons are R_v-linear maps into the original K-section/H0 spaces. Their pure-tensor, coefficient-one and semilinear formulas are checked. For P and T, the target module structures are extracted from these exact accepted maps, rather than replaced by newly inferred actions.

The whole canonical lattice under each named B/P/T map is exactly the native R_v-span of its original integral canonical lattice. The determinant ideal of that image, measured in the original fixed global reference basis, is exactly the native R_v-span of the original determinant ideal. The P and T endpoints are the original omega and omega-squared quotient ideals. The B endpoint is the original finite-Cartier-algebra denominator datum.

The original canBasis/reindex recipe and the ordered Fin index are retained. These are fixed original references, not a claim that every chosen basis is canonical. No extra comparison scalar, finite-free hypothesis or new H0 finiteness premise is introduced.

## Checked sources

The following fifteen new source files form one coherent addition to the preceding tree:

- [OriginalHeightOneFractionFieldCore](../RequestProject/Mumford/OriginalHeightOneFractionFieldCore.lean): canonical fraction-field equivalence and base compatibility.
- [OriginalHeightOneFractionNativeActionCore](../RequestProject/Mumford/OriginalHeightOneFractionNativeActionCore.lean): native coefficient and scalar-action compatibility.
- [OriginalHeightOneNativeFieldAlgebraCore](../RequestProject/Mumford/OriginalHeightOneNativeFieldAlgebraCore.lean): exact K-algebra, scalar tower and native field algebra equivalence.
- [OriginalHeightOneNativeGenericTensorCore](../RequestProject/Mumford/OriginalHeightOneNativeGenericTensorCore.lean): tensor transport, arbitrary-inner-vector semilinearity and coefficient-one normalization.
- [OriginalOmegaNativeGenericH0Core](../RequestProject/Mumford/OriginalOmegaNativeGenericH0Core.lean): actual B/P/T generic maps and literal original H0 formulas.
- [OriginalOmegaNativeTargetModuleCore](../RequestProject/Mumford/OriginalOmegaNativeTargetModuleCore.lean): exact P/T target actions extracted from those maps.
- [LocalCanonicalLatticeSpanCore](../RequestProject/Mumford/LocalCanonicalLatticeSpanCore.lean) and [LocalCanonicalLatticeActualMapCore](../RequestProject/Mumford/LocalCanonicalLatticeActualMapCore.lean): whole-lattice transport helpers.
- [OriginalOmegaNativeGenericLatticeCore](../RequestProject/Mumford/OriginalOmegaNativeGenericLatticeCore.lean): actual whole B/P/T lattice identities.
- [DeterminantIdealScalarSpanCore](../RequestProject/Mumford/DeterminantIdealScalarSpanCore.lean): determinant ideals of native scalar spans.
- [IntegralDeterminantDataConstructorCore](../RequestProject/SerreLambda/IntegralDeterminantDataConstructorCore.lean) and [NativeCartierH0DeterminantCore](../RequestProject/DRR/Divisor/NativeCartierH0DeterminantCore.lean): unchanged previously checked determinant-data recipes reused from the accepted donor closure.
- [OriginalS6QuotientReferenceDataCore](../RequestProject/Mumford/OriginalS6QuotientReferenceDataCore.lean): exact original quotient reference data and literal quotient identifications.
- [OriginalOmegaFixedReferenceLocalLatticeCore](../RequestProject/Mumford/OriginalOmegaFixedReferenceLocalLatticeCore.lean): exact original P/T fixed-reference determinant identities.
- [OriginalCartierBFixedReferenceCore](../RequestProject/Mumford/OriginalCartierBFixedReferenceCore.lean): exact original B denominator reference and determinant identity.

## Validation evidence and limits

All fifteen exact source hashes match accepted producer receipts. The two transferred determinant-data donors retain their original successful 2026-10-14 receipts; the remaining producers have focused successful 2026-10-15 checks. The packet includes thirteen existing ordinary audits with 56 named reports. Every report uses only propext, Classical.choice and Quot.sound, or a subset. The reference-data audit also prints the original recipes. Source comments saying that verification is recorded separately are resolved by these source-bound successful checks.

The recursive project-import closure contains 114 sources. Ninety-nine are byte-identical to the preceding published tree; the other fifteen are exactly the sources listed above. All 210 facets of the fifteen accepted artifact families were rehashed for this packet, together with the exact sources, configurations, successful terminal records, compiler logs and stderr. Compiled artifacts and local verification receipts are not publication payloads.

This is a focused source-and-audit publication, not a whole-branch or CI build claim. Existing broad historical facades are not reclassified as checked.

## Remaining original comparison

These theorems establish the native field, H0, whole-lattice and original fixed-reference identities. They do not yet identify the full local multiplication/exterior-norm map with the original determinant-ideal tensor/dual map. The full typed norm square, basis/atlas transports, cross-prime compatibility and global integral descent remain separate obligations.

The failed coefficient-one and P/T direct K-reference-lattice wrapper candidates are excluded. Their failures do not invalidate the native fixed-reference identities above. The separately accepted direct-K maps and generic fixed-reference helper are also outside this packet. No global Mumford section, intrinsic pairing or metric endpoint is claimed.
