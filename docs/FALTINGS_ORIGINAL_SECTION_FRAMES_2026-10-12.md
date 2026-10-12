# Original section frames and point-fibre evaluation

This checkpoint advances Faltings, *Calculus on arithmetic surfaces* (1984), Theorem 1(iii), printed pp. 396–397. The immediate task is an independent Green metric on the original point fibre, before the recursively constructed determinant metric and its insertion coherence.

Three producer sources construct and identify actual maps:

- `sectionFrameOverUnitIso` constructs the unit-to-module isomorphism from an original generating section and its proved frame property on all subopens.
- `sectionFrameRestrictionUnitIso_inv_apply` identifies the inverse of the actual restricted frame with multiplication by that same original section, using the canonical structure-sheaf restriction isomorphism.
- `geometricComplexPointFrameTransition_eq_evaluation` identifies the scalar change on the actual scheme pullback fibre with evaluation of the original sheaf-frame coefficient. Nonvanishing and the literal coordinate-change law follow on that same carrier.

The [source-bound receipt](../verification/faltings-original-section-frames-20261012/receipt.json) records three successful producer checks and an eight-endpoint recursive axiom audit. Only `propext`, `Classical.choice`, and `Quot.sound` occur. Existing project dependencies match the parent branch byte-for-byte. The historical source-preparation comments remain intact; the receipt applies to their exact accepted hashes.

## Remaining critical path

The original Cartier ideal specialization still needs its narrow geometric input closure checked in the recovered runtime. The original regular-equation producer is already available in source. Common-refinement compatibility and gluing of the independently constructed Green coefficient to an intrinsic point-fibre norm remain separate proof obligations. This checkpoint proves neither the original insertion isometry nor any complete Faltings theorem.

Faltings's insertion-defined determinant metric and theta descent remain distinct from the later comparison with the spectral/Quillen metric needed for DRR. No spectral premise was added to this local-frame construction.

## Current upstream gap refinements

At main `6c80a553a5042bda35c0864f91a40042325870d8`, checked arithmetic-zeta substeps include balanced unit orbits, the finite unit-orbit factor, infinite residue partition and reducible convolution. The actual divisor/H0-orbit identification, original integral H0 realification and metric law, and the geometric fixed-class pole are still separate gates. These arithmetic Dirichlet-series results are not spectral-zeta evaluations.

Mumford `dfb87832ba28ce7da63d42d555ec7bfa42f86f26` supplies `ArithCoh.Mumford.localFiniteFlatNormDeterminantLattice`, with derived local integral frames and basis independence. It is a genuine local predecessor of Faltings's algebraic norm comparison. Global localization descent and attachment to the original divisor H0 modules remain open; no archimedean identity follows from that local result alone.

The [full-paper backward gap tree](FALTINGS_END_TO_END_GAP_TREE_2026-10-12.md) continues to order RR first, then Noether and arithmetic zeta, with all nine major theorem endpoints still open. This checkpoint promotes only the exact section-frame and same-open evaluation producers above.
