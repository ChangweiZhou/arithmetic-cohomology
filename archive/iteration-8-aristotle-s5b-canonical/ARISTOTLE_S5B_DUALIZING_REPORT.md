# S5B arithmetic-surface relative canonical line: in progress

Accepted starting tree: S4 `97ee96adfef2ba5f5631688156936de84533f0aa`, tree `b1dca7a1ca4aa1aa846615f6fcf438523b3afc18`. S4 proof sources and the Mathlib pin remain unchanged.

## Verified mathematical infrastructure

- A separate honest `LCIProjectiveFlatRelativeCurve` refinement records local regular equations for the actual embedding kernel and the codimension relation. The weaker structure is unchanged; no duality or canonical-line conclusion is a field.
- A finite Mathlib weakly regular sequence supplies a proved basis of its actual conormal module I/I², consisting of the equation classes. The proof uses regular-sequence syzygies and elimination of I² coefficients, not a freeness assumption.
- The actual global conormal sheaf i*ker(O_PN→i_*O_X) is finite locally free of rank N−1. Its explicit chart isomorphisms identify it with those equation-normalized I/I² models. Quasicoherence is discharged from the existing arithmetic-surface geometry.
- Actual module-sheaf tensor products, functoriality, universal property and unit isomorphisms are constructed through sheafification. The chart multiplication map is proved an actual tensor isomorphism via a checked local-bijectivity/sheafification criterion. Generic pullback preserves the structure-module unit and genuine local rank-one frames.
- Canonical affine pullback/tilde compatibility is proved by uniqueness of adjoints, reusing S3A's section comparison. The specialization identifies actual ideal pullback with the actual I/I² sheaf, linearly over the quotient ring.
- Local exterior determinant and dual-determinant frames have explicit normalized evaluation. Actual adjunction sheaves are constructed on the source charts, with the correct dual convention. Each arithmetic-surface adjunction chart is proved locally rank one.
- The identity embedding now has a full actual-conormal adjunction comparison. Its specialization to P¹ gives the established O(-2) through the actual global adjunction construction. Regular-hypersurface algebra and the coordinate hypersurface B[T]/(T) also have checked regressions.
- Finite-free-sheaf sections, natural finite-rank coordinates, actual transition matrices and their determinant cocycle laws are checked. The global conormal determinant and inverse-determinant line sheaves are constructed and proved locally rank one. The global adjunction candidate `omegaAdj` is defined using the actual tensor product and actual ambient canonical pullback. Both normalized tensor evaluation isomorphisms between the determinant and inverse determinant are checked. `omegaAdj_locallyRankOne` in `ArithmeticAdjunctionLine.lean` proves genuine invertibility of the global candidate. `ConormalExteriorFrames` identifies its determinant cocycle with actual top-exterior coordinate changes, including the ordered-wedge normalization.

Exact current successful source/dependency/artifact receipts are indexed by `.verification/S5B_PROGRESS.json`. Failed development receipts are retained separately and are not counted as passes. A frozen intermediate14-module checkpoint is recorded by `.verification/CHECKPOINT1_MANIFEST.json`.

## Remaining principal construction

1. Certify the prepared same-cover frame-change isomorphisms and their coherence; actual top-exterior transition and normalized tensor evaluation formulas are proved.
2. Certify the prepared general local complete-intersection/Jacobian regression and its generator normalization.
3. Prove independence of the projective lci embedding, or an intrinsic cotangent-determinant comparison. Until then the object will be named `omegaAdj`, not intrinsic `omegaRel`.
4. Extend the available local comparisons to the intrinsic cotangent determinant; the full P¹ identity-embedding adjunction regression is proved.
5. Run the required final full build, forbidden-token scan, endpoint axiom audit and exact acceptance hashes.

## Explicit scope limits

Regular-total-space→lci is not claimed: the pinned library lacks the required integrated regular-local/scheme lci infrastructure. The geometric regular-immersion refinement is an explicit additional hypothesis. O(-N−1) is the exact shared S5A projective canonical twist; its determinant-of-differentials/Euler-sequence comparison remains separate. No arbitrary arithmetic-surface cohomological duality or Morrow residue theorem is assumed or claimed.

The principal S5B exit and final acceptance remain open.
