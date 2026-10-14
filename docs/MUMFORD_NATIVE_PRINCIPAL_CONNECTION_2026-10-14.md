# Checked principal coordinates of the constructed positive norm

The original cyclic tensor-dual and full principal-conjugacy declarations now
have checked narrow cores, `PositiveNormCoordinateCore` and
`PositiveNormPrincipalConjugacyCore`. Their ordinary audit prints eight reports
using only `propext`, `Classical.choice` and `Quot.sound`.

`LocalPositiveNormPrincipalEvaluation` directly reuses those checked declarations
with the previously checked `localOriginalPositiveNormRatio_generator` and
canonical tensor-fraction evaluation. Its two ordinary audit reports use only
the same standard axioms. This receiver does not reconstruct the cyclicity,
coordinate conjugacy, determinant norm or inverse-dual evaluation proofs.

For the actual multiplication equivalence P tensor_B P to T over a finite
commutative algebra B over a commutative local domain R, an invertible B-module
P, a basis of B, a fraction field K and nonzero reference scalars dT,dP,dB,
the first theorem derives the full principal conjugacy of the constructed
`localOriginalPositiveNormRatio`. Its determinant frames are those transported
through this same multiplication. The second theorem proves on every integral
source tensor that the actual K-evaluation is multiplied by dP^2/(dT*dB).
Neither a norm-line comparison nor a generator/scalar equality is an input to
these two specialized results.

The original arithmetic curve's H0 quotient identifications, computed reference
scalars and fixed original ideals remain a separate geometric attachment.
This is a checked native finite-algebra connection, not a claim of global
Mumford descent, the exponent-13 theorem or a metric identity.

## Exact compilation boundary

The three named core/receiver files and both ordinary audits passed focused
Lean 4.28 checks with exact source and import-artifact qualification. Detailed
terminal and configuration records remain local.

Two compatibility facades, `FiniteNormPositiveCoordinateConjugacy` and
`FiniteNormPositivePrincipalConjugacy`, re-export the moved declarations.
Their old imports and complete unmoved headers remain unchanged; the moved
declarations occur only in their cores. These mechanical facade changes are
included atomically to avoid duplicate names. Their broad geometric import
closures were **not compiled**. Historical source-only comments on the facades
do not negate the focused core checks and do not certify the broad imports.
