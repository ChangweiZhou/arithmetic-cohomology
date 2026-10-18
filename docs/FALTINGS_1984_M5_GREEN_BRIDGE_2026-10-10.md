# Faltings (1984) Theorem 1(iii): M5 Green to finite divisor product bridge

Date: 2026-10-10
Base: main@dfdb0933f4924c3e1a502d1e18a337a6d8d9ec08
Primary source: Faltings, Calculus on Arithmetic Surfaces, printed pp.390, 393, 395–396.

## Avoid duplicate analytic and determinant work

Recent full-tree audit found main already contains:
- RequestProject/Archimedean/M5ArakelovGreen.lean: Green data indexed by ACTUAL complex rational points, with an off-diagonal function g(P,Q), symmetry, zero-mean, and an independently supplied smooth line metric.
- RequestProject/Archimedean/M5GreenConstruction.lean: symmetry, normalization and eigenmode inversion derived from ArakelovGreenSpectralData. However ArakelovGreenSpectralDataExists is a *named Prop input*. Its fields explicitly include Mercer kernel convergence and Fubini; the existence proof for the real compact Riemann surface is not constructed. The output metric is also taken separately as an argument.
- RequestProject/FiniteHermitian/DeterminantLine.lean, DeterminantMap.lean and HarmonicDeterminant.lean: genuinely constructed finite Hermitian determinant-line maps and norms.
- RequestProject/DRR/Divisor/CurveInsertionMaps.lean: genuine arithmetic determinant-line insertion for finite-flat Cartier divisors and nonacyclic cohomology, still without complex Green-compatible metric.
- Faltings/Calculus/ReducedGreenMetricPrimitive.lean and ReducedGreenMetricProduct.lean, kernel checked and merged in PR #26: numerical reduced-divisor potential, positive point product and normalization.

None of these are reimplemented. This branch only connects them at the correct off-diagonal pointwise interface.

## Mathematical content: new Lean targets

File RequestProject/Faltings/Calculus/M5GreenFiniteMetricBridge.lean:

For G : M5ArakelovGreenData C sigma hSmooth L, define
  G_mul(P,Q) = exp(-g(P,Q)) for P != Q,
  G_mul(P,P) = 0.
This uses the **exact Faltings convention** g(P,Q)=-log G(P,Q) from p.393 and does not evaluate the singular log on the diagonal. The diagonal is assigned zero for the multiplicative function, and the finite reduced-divisor pair potential never applies log there.

Prove from the existing M5 Green symmetry:
- G_mul(P,Q) = G_mul(Q,P) and G_mul(P,Q)>0 when P!=Q;
- log G_mul(P,Q) = -g(P,Q) for distinct geometric points;
- the explicit finite metric factor C(S) on Finset(ComplexRationalPoint C sigma) is positive;
- C(S∪{P}) = C(S) * product_{Q in S} exp(-g(P,Q)), P not in S;
- C({P,Q})=exp(-g(P,Q)) for distinct P,Q.

This removes a separately supplied symmetric positive Green function in the finite metric result: only the existing **M5 geometric Green data structure** is an input.

## Crucial limitations (Issue #24 stays OPEN)

M5ArakelovGreenData is itself a **named analytic input**; its geometric construction is conditional on spectral data existence, which packages convergence. It contains a smooth line metric as a field, NOT the theorem equating that metric to the Green-factor norm. This bridge therefore proves a well-defined finite point-insertion factor *on actual geometric points*, but NOT:
- production of the actual Arakelov Green kernel without spectral-data hypotheses,
- canonical admissible fibre metric / residue norm at repeated or colliding points,
- base-change of DRR.Divisor.arithmeticInsertion to complex geometric determinant lines and an isometry for that constructed norm,
- theta/Jacobian descent, full Faltings Thm1 and global 1984 RR.

No metric is manufactured by pulling back through an arbitrary isomorphism, and no geometric isometry is a field of the new theorem. Avoid claiming full 1984 formalization.

## CI acceptance

Use existing Faltings workflow; compile RequestProject.Faltings and audit new endpoints, and scan forbidden proof escapes. No parallel workflow and no all-project build claim. Pending CI for this branch.
