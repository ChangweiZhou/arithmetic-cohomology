# Original projective differential and orientation formulas

Three existing producer files now pass local Lean checks unchanged:

- `ProjectiveCoordinateDifferentials`: the literal two-chart coordinate-ratio identity and its universal Kähler differential transition.
- `ProjectiveRatioJacobianDeterminant`: the determinant of the genuine ratio Jacobian, including the inverse-coordinate exponent and sign.
- `ProjectiveComplementOrientation`: the exact orientation factor from deleting different denominator coordinates, derived from the original permutation matrix.

The ordinary six-report audit uses only propext, Classical.choice and Quot.sound. The checked producer bytes were already on the branch; this checkpoint adds their audit and status note. Detailed verification records remain local.

These are inputs to the original signed top-exterior coordinate comparison. The naturally ordered Jacobian action, full projective top-differential sheaf isomorphism, intrinsic relative dualizing identification, and global Mumford construction remain separate steps.
