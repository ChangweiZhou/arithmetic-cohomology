# Decision (2026-10-28): direct proof of the horizontal adjunction step

The horizontal step `actualRRHorizontalConstant_canonical_intersection`
(2·b_E + P·(P+ω) = 0) will be proved DIRECTLY:
1. residue isomorphism ω_X(P)|_P ≅ ω_{O_L/O_K} (finite part; degree via
   different/discriminant, Mathlib's discriminant and Minkowski covolume);
2. archimedean part from `hcanonical` (the Green/residue metrics make
   O(−P)|_P ≅ Ω|_P an isometry by construction).

The ~175-module draft route through the global Serre-trace determinant
(FaltingsRRActualAdjunctionComplexScalar and its closure: trace rows, Cartier
cones, frozen packets, "Serre trace = sum of residues") is ABANDONED and must
not be repaired or extended. Its sources stay in the tree for reference only;
they are not on the build path of the final theorem.

The currently open statement `actualRRAdjunctionCanonicalScalar_residueDet`
(rr/FaltingsRRActualCanonicalResidueDeterminant.lean) belongs to the abandoned
route and will be removed once the direct proof replaces the dependency of
`actualRRHorizontalConstant_canonical_intersection` on it.
