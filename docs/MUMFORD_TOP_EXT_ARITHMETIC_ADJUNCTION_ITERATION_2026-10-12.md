# DRR/Mumford: Original top-Ext adjunction and integral Serre line

**Work branch:** `codex/mumford-branch` (existing; no new branch).

## Original geometric changes

1. `RequestProject/RelativeCanonical/ArithmeticAdjunctionCommonCharts.lean`.
   Derives an ACTUAL common source cover from the original
   regular-immersion equation atlas and the original projective
   standard-coordinate atlas. On each common open, the normal
   determinant frame is the true inverse of the original conormal
   frame, while the ambient canonical frame is pulled back from the
   actual projective `O(-N-1)` chart. Builds a global sheaf
   isomorphism `omegaAdj C ≅ chartModule(commonCover, normal*canonical)`.
   The product is derived from the true tensor-sheaf construction.

2. `RequestProject/RelativeCanonical/ArithmeticExtAdjunctionBridge.lean`.
   Reuses the original S6 `atlasExtDescentLine C.regularImmersion`,
   with its bona fide Yoneda top-Ext classes and explicit
   equation-change matrix. Specializes
   `atlasExtDescentNormalIso` to the EXACT original arithmetic
   embedding/conormal sheaf, proving the global Ext line is isomorphic
   to the existing normal-determinant sheaf. Adds the genuine local
   and common-affine refinement comparisons, and the actual formula
   `Ext_transition = original_embedding.app(V)(det(equation_matrix))`.
   Produces an Ext-based global adjunction and the original
   conormal-versus-Ext **evaluation isomorphism in both orientations**.

3. `RequestProject/RelativeCanonical/ArithmeticExtIntrinsicAdjunction.lean`.
   Composes the original conormal-top-exterior normalization with the
   top-Ext evaluation; the source is the actual sheafified exterior
   presheaf of `immersionConormalSheaf C.embedding`. It also uses
   the original projective **top Kähler sheaf**, not merely the named
   `O(-N-1)` twist, to identify
   `topExtDescent ⊗ pullback(topDifferentials ambient) ≅ omegaAdj C`.

4. `RequestProject/Mumford/CriticalPathExtSerreLambda.lean`.
   Applies the existing original S4/S6 determinant-of-cohomology
   transport `arithmeticLambdaIsoMap` to the actual top-Ext
   adjunction sheaf isomorphism. Composed with the already existing
   trace-induced integral `unitSerreLambdaEquiv`, this gives the
   precise `O_K`-linear candidate map
   `lambda(O_X) ≃ lambda(topExtDescent ⊗ ambientCanonical)`.
   No new scalar, Picard-class stand-in, arbitrary trace or
   free rank-one module is introduced.

## Evidence, ownership, exact remaining gate

The original affine/global conormal cokernels and original
Kähler projection have **previously published successful
independent kernel and standard-axiom receipts**, at
`verification/original-conormal-cokernels-checked-20261012`,
`verification/original-conormal-formula-checked-20261012` and
`verification/original-projection-formula-checked-20261012`.
Those do NOT certify any NEW files in this iteration.

The new four source modules and new verification files have **not**
been Lean-compiled, run, or axiom-audited, as explicitly instructed.
No GitHub Actions job and no new branch were created. The proof
declarations remain CANDIDATES even though no new `sorry` or
`axiom` declarations are introduced.

**Open mathematical frontier:** compare the embedded lci
fundamental-class adjunction on the ORIGINAL curve to the intrinsic
relative Grothendieck dualizing complex and TRACE, with
presentation/embedding independence. Then construct the one
canonical general-genus Mumford section in the original native
determinant/Deligne lines, derive its SAME local finite-prime orders,
and prove the SAME map's Serre/GAGA--Quillen/Deligne metric
isometry before extracting the arithmetic-degree identity.
No such general canonical Mumford theorem or metric comparison
is asserted by these commits.
