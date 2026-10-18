# Original naturally ordered projective Jacobian

The three existing sources `ProjectiveCoordinateDifferentialMatrix`, `ProjectiveComplementPermutationAction` and `ProjectiveOrderedDifferentialMatrix` now pass local Lean checks unchanged.

They construct the coefficient matrix from the literal projective coordinate sections, prove its action on the genuine universal differentials, and carry that action into the natural increasing coordinate orders. The determinant includes the exact denominator-label sign and inverse-coordinate exponent. No matrix action or determinant equation is supplied as a premise.

All three producer checks and the ordinary seven-report audit passed. The reports use only propext, Classical.choice and Quot.sound. The original producer bytes were already on the branch; this checkpoint adds the audit and short status note. Detailed verification records remain local.

The next geometric join is the actual projective Kähler sheaf basis and its top-exterior coordinate cocycle. The full ambient top-differential isomorphism and intrinsic relative dualizing identification remain open.
