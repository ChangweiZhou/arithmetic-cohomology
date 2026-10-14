# Checked native positive norm and quotient mate

Four bounded Lean 4.28 core producers passed with their exact published bytes:
`DRR.PairingMaps.EvaluationCore`, `Mumford.PositiveNormRatioCore`,
`Mumford.FiniteNormMultiplicationCore` and `Mumford.LocalPositiveNormRatioCore`.
The two ordinary audits in this packet print seven and eight reports; every
report uses only `propext`, `Classical.choice` and `Quot.sound`.

The first two cores reuse the existing canonical insertion evaluation and
inverse-line cancellation to construct `ratioFromNormSquare`, the actual
positive quotient mate of the given determinant square. Its generator theorem
retains the literal native dual functionals and the square's generator equation.

The finite-algebra cores go further: over a commutative local base R, with a
finite commutative R-algebra B, a basis of B, an invertible B-module P and an
actual B-linear multiplication equivalence P tensor P to T, they construct
`localOriginalPositiveNormRatio`. The original top-exterior norm square and
canonical quotient mate prove its coefficient-one generator and equality of
the entire integral maps for different auxiliary bases. No norm-line map,
norm equality or scalar conclusion is supplied for this specialization.

The existing `FiniteNormSquare` and `LocalFiniteNormSquare` sources were
restored and checked unchanged. The multiplication proof only needed the
explicit restrict-scalars application simplification. The positive norm proof
needed the correctly directed determinant-coordinate equivalences and the
same derived exterior-line invertibility instances in its independence proof.

## Compatibility facades and exact check boundary

The four original facade modules `DRR.PairingMaps.Evaluation`,
`Mumford.FiniteNormOriginalRatio`, `Mumford.FiniteNormPositiveRatioGenerator`
and `Mumford.FiniteNormGeometricMultiplication` now import these cores and omit
only the moved declaration sections. All pre-existing imports and all unmoved
code remain unchanged. These mechanical facade edits are included atomically
to avoid duplicate declaration names. Their broad geometric import closures
were **not compiled** in this checkpoint; the retained source-only comments
on those facades continue to apply to their unchecked receiving code.

The four core producers and both audits passed focused checks. Their ordinary
terminal records and exact source/configuration/import-artifact receipts remain
local. This checkpoint does not certify the original curve/H0-to-S6 attachment,
principal-coordinate conjugacy, global gluing or the exponent-13 theorem.
