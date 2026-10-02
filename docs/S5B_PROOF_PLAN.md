# Constructive S5B proof chain

All objects below concern arithmetic surfaces. The legacy geometric Lean structure remains unchanged.

1. `RegularRelations`: prove the coefficient-in-ideal consequence of a relation by induction on the last regular equation. Reducing modulo the preceding ideal forces the last coefficient into that ideal. Eliminate it, then apply the induction hypothesis.
2. `ConormalBasis`: express each element of I² as a linear combination of the original equations with coefficients in I. Subtract such a combination from a relation modulo I² and apply step1. This proves actual linear independence; generation follows from generation of I.
3. `RegularSequenceBridge` and `ListConormalBasis`: connect that induction to the pinned Mathlib `IsWeaklyRegular` sequence, not a new freeness assumption.
4. `LCIAtlas`: apply the basis to actual embedding kernels on affine opens. The geometric input is local regular equations, not their desired conormal conclusion.
5. `AffinePullback`, `ConormalBaseChange` and `ConormalSheaf`: compare the actual sheaf i*ker(O_Y→i_*O_X) with the actual affine module (B/I)⊗_B I ≃ I/I².
6. `DeterminantLocalFrame`: form the actual exterior determinant and its dual with explicit normalized evaluation. Glue via the functorial determinant transition functions, rather than choose a global basis.
7. Tensor with the pullback of S5A's exact shared O(-N-1). Establish invertibility and actual adjunction.
8. Prove an intrinsic cotangent-determinant comparison or embedding-change invariance before releasing `omegaRel`.

Steps1–8 are a plan, not a claim that all have passed. The current checked receipt map is authoritative for focused compilation; full acceptance additionally requires the final repository build and endpoint audit.

## Embedding-independence route to reconstruct

For a smooth change of ambient space Y→P and compatible regular embeddings of X, prove the conormal short exact sequence

0 → I_(X/P)/I² → I_(X/Y)/I² → Ω_(Y/P)|X → 0,

and the compatible ambient canonical-line formula. The determinant of the extra relative differential term then cancels between the conormal dual and the ambient canonical line. Applying this to the product of two projective ambient spaces compares their adjunction lines; compatibility over triple products supplies the cocycle law.

This is the exact structural route, not a cited theorem. The smooth-ambient-change conormal sequence, canonical-line comparison and determinant cancellation/coherence all need checked maps. A proof of equal ranks, or a `Nonempty` of some line isomorphism, cannot replace them.

The affine pullback comparison is constructed by adjunction uniqueness: actual affine pushforward/global sections equals restriction of scalars by ΓSpec naturality; tilde/pullback and scalar extension/tilde are then left adjoints to that same functor. This produces a canonical comparison map, rather than choosing an isomorphism by rank.

## Checked global-line bridge and next comparison boundary

The global determinant and inverse determinant now use the actual conormal transition matrices, with checked cocycle laws. `ChartTensor` proves multiplication is an isomorphism of the actual sheafified tensor product by proving the map is bijective on all subopens of each chart. `DeterminantDuality` consequently proves both evaluation isomorphisms to the structure module. This avoids assuming that the unsheafified tensor presheaf is already a sheaf.

The prepared next chain derives scalar coordinates from genuine line-sheaf restriction frames, reconstructs the line as its own chart cocycle, and transports the actual tensor equivalence. This proves local rank one of the global `omegaAdj`. Separate prepared regressions treat the identity embedding, the local complete-intersection module with its dual-conormal convention, and the actual Jacobian determinant of coordinate differentials.

The intrinsic comparison is a different theorem: for two projective regular immersions of the same arithmetic surface, construct an isomorphism of their adjunction lines, compatible with refinements and satisfying the three-embedding cocycle. The local presentation cotangent maps and homotopies in the pinned library are available ingredients. They do not yet furnish a sheaf-level determinant comparison or the required compatibility with the ambient canonical twist. This boundary must remain explicit when reporting progress.
