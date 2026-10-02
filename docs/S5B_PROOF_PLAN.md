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
