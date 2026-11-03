# Original smooth-injectivity and adjunction integration

Read-only review, 2026-10-12. Current accepted Mumford head: `594cebb86ca0b7b8fb0780d9dbe821fecd557a6b`. The three candidate blobs were fetched at its ancestor `964562bbd690f057aaed0012f429861aba871548`; the sole publisher confirms they are unchanged through the current head. Exact hashes and the source/artifact inventory are in `SOURCE_ARTIFACT_INVENTORY.json`. No new proof edit, check or artifact transfer was made for this review.

## What is now available

The original geometric conormal differential equals the original affine extension's cotangentComplex. The original Kähler projection equals its toKaehler map. Their affine cokernel globalizes over the true ambient-affine preimage cover to `originalGlobalConormalIsCokernel`. These are actual original sheaf arrows, with ordinary audits. The output is right exactness; it does not assert injectivity at singular fibres.

## Smooth injectivity: useful existing proof, incomplete original-curve attachment

`OriginalConormalAffineCotangentExact.lean:121` proves injectivity of `cotangentComplex ∘ cotangentEquiv` from formal smoothness of both the ambient ring and quotient. Its proof uses `smoothPresentationCotangentEquiv_cotangent`, then takes the first component. The latter splitting producer already has a retained artifact. The candidate's closure is 11 project sources; only its own artifact is absent. Its current module/public-import header is incompatible with the retained non-module predecessors, as the earlier captured check established. This is a header repair opportunity, not missing mathematical exactness.

The candidate is expressed on the kernel tensor carrier. Our accepted original-arrow equality makes repeating its middle-exactness construction unnecessary. For the actual smooth complex fibre, the useful attachment must instead identify the original section-ring extension's scalar actions and supply its two formal-smoothness instances from the geometry. Merely adding those as new interface premises would not produce the missing original-curve theorem.

`ComplexFibreSmoothCotangentSplitting.lean:31` derives smoothness of the actual curve-chart section algebra from `hSmooth`; `:42` constructs the splitting for the complementary-coordinate polynomial extension. `ComplexProjectiveAmbientPolynomial.lean:16` supplies the actual polynomial/ambient-section algebra equivalence, and `ComplexFibreEmbeddingCoordinates.lean:56` gives the coordinate-map square. These are the relevant original-object identifications. The polynomial extension and the extension built from the original scheme section map must not be treated as definitionally identical.

The incoming `ComplexFibreOriginalConormalCotangentExact.lean` specializes generator normalization, middle exactness and quotient surjectivity; it has no smoothness parameter and proves no injectivity theorem. Its 40-source closure has five absent artifacts in the retained slice: the two incoming candidates, CoordinatePolynomialExtension, ChartSections and ProjectiveCoordinateComplementGeneration. Those are artifact-presence observations, not a claim that exact donors elsewhere do not exist.

## Adjunction and GAGA boundary

Existing `complexFibreLocalizedTensorAdjunction` constructs the determinant map for the actual polynomial cotangent sequence after two scalar extensions, with a literal wedge/lift formula and basis independence. `complexFibre_exists_intrinsicAdjunctionSheaf` supplies local sheaf isomorphisms to the original Kähler sheaf. The remaining attachment is to transport the same original sheaf sequence through the actual chart-ring comparisons, identify its determinant source, and prove the local maps agree on overlaps. The new right-exactness theorem supplies the original sequence but does not itself prove this determinant-map comparison.

The union of the existing complex-geometry/adjunction sources inspected here contains 198 project sources, with 42 artifacts absent in this retained slice. No restoration or broad build is proposed. The much smaller union of the accepted original sequence and existing smooth splitting has 94 sources and no absent artifacts, but it does not by itself discharge the original geometric smoothness/coordinate attachment.

Even after that attachment, `Theorem1ActualAnalyticSerreGaga.lean:71` requires actual dual-H0 identification, and `:83` separately requires the algebraic pairing and its trace compatibility with the oriented analytic integral. The H0 rank/algebraization inputs also remain. Neither the incoming injectivity candidate nor the new cokernel theorem supplies these inputs.

## Separate uncompiled integration candidates

The original algebraic-to-integrated determinant transport adapter remains uncompiled in the source-bound DRR integration package. The actual spectral-norm-to-M5 adapter is also uncompiled in the Wentworth integration package. Their absent heavy prerequisite artifacts have not been rebuilt, and neither package is counted as part of this accepted right-exactness milestone. The normalization dictionary remains evidence only; no analytic constant was changed.
