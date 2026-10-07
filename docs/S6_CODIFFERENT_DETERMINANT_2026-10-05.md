# S6: geometric codifferent comparison and integral determinant transport

2026-10-05 UTC. This extends the published finite-model checkpoint `1f175aa07abe45eb1251cea97f5b499cc84d2ced`.

## Checked mathematical progress

1. `arithmeticS3BSerreTwoTermInverse` is the actual requested map from `DRR.dualD P.d` to the finite projective model of the independently constructed adjoint twist. `arithmeticS3BSerreTwoTermInverse_isQuasiIso` proves `ArithCoh.IsQuasiIso`. Its composite with the original trace comparison is homotopic to the identity; compatible inverse choices are homotopic. The original negative transpose and full cokernel remain present.
2. `curveCoefficientCechTensorIso` compares the actual finite-cover complex after tensoring by a finite projective coefficient with the Čech complex of the actual coefficient sheaf. Its section maps commute with the original restrictions; it is an isomorphism of the actual complexes.
3. For the codifferent coefficient, `arithmeticSerreGeometricCodifferentHomologyIso` identifies all-degree geometric coefficient cohomology with the original reversed codifferent complex. `arithmeticSerreGeometricCodifferentHomologyIso_comm` proves the square with the actual common-model maps. The source and target trace formulas in `S3BSerreCodifferentComparison` identify evaluation with `Algebra.trace ℚ K`, using the existing number-field codifferent identification. No trace or desired geometric quasi-isomorphism is supplied as a premise.
4. `integralTwoTermDeterminantTransport` constructs a genuine integral linear equivalence between the tensor determinant lines of a two-term quasi-isomorphism. It uses the actual split acyclic cone and its coordinate determinant, with the explicit graded sign. Section independence, identity, and homotopy invariance are checked as equalities of linear equivalences. Rank-one projection/inclusion sign regressions are checked. The modules may be finite projective and nonfree over the integral base; generic-fibre bases determine actual determinant lattices.
5. `arithmeticSerre_lambdaClass` exports the existing Picard-class consumer applied to the actual geometric quasi-isomorphism. This is a useful consequence, not the canonical line-level S6 exit.

## Verification

Twelve modules have successful focused receipts matching their current source hashes:

- `FiniteModelCodifferentTensor`
- `S3BSerreCodifferentComparison`
- `S3BSerreCoefficientCech`
- `S3BSerreGeometricCodifferent`
- `S3BSerreTwoTermComparison`
- `S3BSerreTwoTermHomotopy`
- `S3BSerreTwoTermInverse`
- `S3BSerreCodifferentAudit`
- `IntegralDeterminantLineMaps`
- `IntegralTwoTermDeterminantTransport`
- `IntegralDeterminantTransportAudit`
- `ArithmeticSerreClass`

The two executed named audits contain 20 codifferent/two-term/geometric coefficient endpoints and 12 determinant/sign endpoints. Every closure is limited to `propext`, `Classical.choice`, and `Quot.sound`. The class consequence compiles but is not included in these 32 named closures yet. No full-repository build is claimed for this tranche.

## Still open: full S6 is not complete

The determinant transport composition law, changes of generic bases, and its integration with model/geometric naturality still require proofs. The reversed-dual determinant adapter and chosen-model Serre determinant assembly are under construction. Fixed-roof lift or inverse independence is not all model/cover/naturality coherence. The specified projective-line normalization must remain a regression of the actual canonical map.

The canonical integral `SERRE_lambda` endpoint must include those compatibilities before S6 is frozen. No post-S6 analytic work, embedding independence, CUBE, or MUM is established here.
