# Mumford cross-branch donor-first reverse-bisection audit — October 13, 2026

Repository: ChangweiZhou/arithmetic-cohomology. Mumford baseline 38fc7f936a696a9a222abcef37d13244eb10b58b; DRR b08795abfade68d08201b2db09e574855682fc88; Faltings 6f975fc5997edbe8b0d43306c29d0d05cac147a7; Jorgenson d9cd5abd8bc95765df127b7de4faa3d888089aac; Wentworth 0555fd026df611c2a30a012ac9dac4df0369fe83; main ebf5dd54181dd79c9b51484058c8e41057255f02. No merges, builds or CI performed for this audit.

## Reverse dependency scan

- Arithmetic Noether / exact Quillen degree -> one original canonical Mumford-12/13 section and own node orders -> intrinsic Deligne comparison and same-map metric -> H0/H1 Serre/GAGA.
- The canonical global section -> original integral finite-flat norm/gluing across all height-one primes -> locally atlas-independent Q2/Q1-to-P/B original S6 map -> H13 original finite determinant K-coordinate comparison.
- Intrinsic construction separately needs cotangent-complex/dualizing and embedding-choice independence. Existing polynomial node or formal fractional ideal identities are not enough.

## Reusable cross-branch producers

| Receiver issue | Donor and exact source | Last mathematical interface |
|---|---|---|
| G1.9 local original S6 norm | Already on Mumford: OriginalS6ActualPositiveNormAtlasIndependence.originalS6HeightOnePositiveNorm_allAtlases source; checked OriginalS6ReferenceCoordinatesCore donor reported in commit aff579f3. | Narrowly compile the six original actual-K-coordinate source modules and their H11–H13 dependencies. The complete G1.9 proof remains a source candidate, NOT checked. |
| Global determinant coherence | DRR OriginalDoubleSupportedS6Exact, OriginalFiniteGeometricGradedDeterminant and SquareZeroIntegralDeterminantScalar (latter narrowly checked) are ABSENT on Mumford; DRR double-Kernel/sheaf source is another donor. | Transfer needed imports and compare *same* Mumford Q1/Q2/B determinant maps; DRR arithmetic E/F swapping is not an intrinsic global Mumford section. |
| Original node signs and vertical orders | main NodeCokernelBranchSwapDeterminant, absent on Mumford, and existing Mumford NodeIntrinsicAdjunctionDual, MumfordIntegralNodeDescent, CriticalPathLocalGlobal. | Identify the actually constructed original Mumford section and its OWN global orders; algebraic conditional local descent does not construct the section. |
| Original adjunction / O(p) metric | Faltings original Green dual metric, first-jet source ComplexFibreOriginalGreenDiagonalJetLimit, and original point-Cartier residue bridge; many sources absent on Mumford. | Exact original cotangent/dualizing embedding-independence, Green-to-Quillen comparison; local jets do not imply intrinsic metric equality. |
| Serre/GAGA | Mumford already has ArithmeticOriginalTopExtGeometricTrace, ArithmeticOriginalTopExtSerreDeterminant and main-derived GagaActualSerreFunctional/GagaLiteralSerreTrace. | Absolute intrinsic trace, orientation and original determinant comparison remain; DO NOT rebuild generic derived trace or H1 determinant algebra. |
| Analytic constants | Jorgenson scalar eta/Epstein, Wentworth Haar/neck and Faltings Green sources. | Same original Mumford section's Quillen/Deligne norm and numerical arithmetic degree, not arbitrary adjusted scalars. |

Direct import check: DRR SquareZeroIntegralDeterminantScalar is absent and needs SquareZeroDeterminantCore not on Mumford. DRR OriginalDoubleSupportedS6Exact is absent and needs at least OriginalDoubleSupportedBothShortExact and OriginalDoubleSupportedH0Projective, likewise absent. Faltings ComplexFibreOriginalGreenDiagonalJetLimit is absent and directly needs its original regularized quotient and Cartier simple-zero modules, both missing. This is dependency transfer, not one-line import.

## Deduplicated remaining Mumford interfaces, AFTER hypothetical donor merge

M1. Verify the source-written local S6 norm atlas equality on original Q2/Q1 and P/B lines.
M2. Produce a single genuine K-generic finite-flat norm and identify every height-one localization with it (cross-prime, not fixed-v atlas independence).
M3. Descend the local maps to a GLOBAL Dedekind determinant/norm line.
M4. Prove intrinsic Deligne pairing and independence of Cartier/divisor choices.
M5. Prove intrinsic cotangent/dualizing determinant and different-embedding naturality.
M6. Construct the actual canonical original Mumford-12/13 generic section, not a target-shaped hypothesis.
M7. Compute its own vertical orders and the absolute base-unit/normalization.
M8. Attach the exact H0/H1 GAGA–Serre orientation and determinant comparison.
M9. Establish same-map Quillen/Deligne isometry, Bott–Chern and arithmetic Noether degree.

**Nine distinct remaining interface/program units** at this planning granularity, not nine single Lean lemmas. Only M1 has a source-written receiving endpoint; it is not kernel-certified. Estimated full endpoint **30–55 focused iterations after successful selective integration (point estimate 40)**. The next genuine mathematics is M2 cross-prime norm coherence; certifying M1 first prevents downstream reliance on an unelaborated source statement. The analytic M8–M9 may dominate the forecast. No Lean proof was changed.
