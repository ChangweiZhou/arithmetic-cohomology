# S5A statement audit

Accepted proof base: 97ee96adfef2ba5f5631688156936de84533f0aa, tree b1dca7a1ca4aa1aa846615f6fcf438523b3afc18.
Pinned Mathlib: 8f9d9cff6bd728b17a24e163c9402775d9e6a365. No pin change.

## Degree indexing
The formula with natural-number `N-q` is valid only for `q ≤ N`.
For example N=1, q=2, n=-2 over Z: the left side with truncated subtraction is H0(O(0))=Z, while the right side is Hom(H2(O(-2)),Z)=0.
An all-integer formulation uses negative-degree vanishing instead; no unrestricted natural-subtraction theorem will be asserted.

## Complex cohomology versus derived perfectness
For general R, a perfect complex need not have projective cohomology. On P0_Z consider E=[O --2--> O] in degrees 0,1. Its H1 is Z/2. The derived dual has H0=Z/2 (after the appropriate dual-degree placement), whereas Hom(H0(E),Z)=0. Thus a general complex cannot have the asserted ordinary-Hom perfect cohomology pairing. The correct target is a canonical derived duality quasi-isomorphism, with a cohomology perfect-pairing corollary only where the required Ext obstruction vanishes (for example projective cohomology). The precise unshifted dual complex lies in degrees -1,0 and has H0=Z/2; its degree -1 cohomology is zero.

The termwise twist duality is unaffected: its relevant cohomology modules are finite free; finite-projective coefficients remain projective. No free-basis choice is permitted for a nonfree coefficient module.

## Normalization
The top trace extracts the coefficient of X0^-1...XN^-1 in the fixed ordered standard-coordinate Cech convention. This removes arbitrary linear-isomorphism choices. 'Basis independence' cannot mean that extracting the first coefficient in an arbitrarily rescaled basis gives the same functional. It means independence of auxiliary presentations/representatives, with the explicitly normalized generator held fixed. Coordinate-change invariance requires the compatible canonical-line transformation and orientation signs, not a fixed untransformed generator.
