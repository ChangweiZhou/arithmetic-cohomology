# DRR CP2: local-unit nodal chart covariance and cokernel cocycle (2026-10-11)

**Branch:** codex/drr-branch. **Lean status:** uncompiled source candidate. No successful axiom audit or CI receipt is claimed.

## Why this edge matters

The earlier ThickNodeCotangentDeterminant calculation establishes that the actual cokernel of the original nodal map Omega_(A/R) -> omega_(A/R), for A=R[x,y]/(xy-t^e), is R/(t^e) and computes its inverse-ideal determinant and finite section orders. A global discriminant must also glue these presentations across nodal charts.

Unit changes on O_(K,v) need not extend to units of O_K. Therefore a global-unit-only argument cannot establish chart independence.

## New original-algebra producers

In RequestProject/Mumford/NodeChartUnit.lean (over ANY commutative ring R):

1. cokernelNormalized: the ORIGINAL NodeOmega/nodeCanonicalMap cokernel is canonically identified with R/(pi), reusing the actual nodeDefectEquiv and nodeResidueEquiv.
2. residueQuotientEq_mk and residueQuotientEq_cocycle: equality-of-ideal quotient equivalences fix [a] for every a in R and satisfy the strict triple cocycle.
3. cokernelEq and cokernelEq_cocycle: these literal quotient-identity maps induce isomorphisms of the original cokernel modules, with a proved strict cocycle, not a hypothetical sheaf or Mumford input.
4. unitParameterIdeal, cokernelUnitChange, unitThickIdeal: the construction respects arbitrary u in R^×, including local DVR units not extending globally.
5. unitChartPolynomial and unitChartPolynomial_nodeEquation: the explicit substitution x' = u^e x, y' = y sends x'y'-(ut)^e to u^e (xy-t^e).
6. unitChartNodeAlgHom and its coordinate identities: this polynomial change descends to a real algebra homomorphism on the original nodal coordinate rings.
7. nodeCotangentMap_unit_covariance: the project's original coordinate map (a,b) -> a*x-b*y commutes with the indicated x/dx rescaling, without inserting an arbitrary scalar in the target.

The algebraic identity holds for every commutative base R, including DVR localizations. It is stronger than an equality of determinant classes, and supplies genuinely normalized transition maps.

## Still open, with no implicit assumption

The constructed normalized cokernel transition has NOT YET BEEN PROVED equal to the map induced by the explicit coordinate-ring transformation on the ORIGINAL sheaves Omega and omega and their canonical map. The latter needs the actual dualizing/conormal transformation and its signed compatibility square. The complete etale-chart changes and sheaf gluing on a specific arithmetic surface are also open. CP1 still needs the canonical generic Mumford section; its finite order comparison and true Quillen/Deligne/Faltings metrics including the 2pi constants are not supplied here.

The next critical proof is the naturality square for nodeCanonicalMap under unitChartNodeAlgHom, followed by cover gluing and the global determinant. No new MumfordIso or target-shaped data structure is introduced.

## Verification and resources

The source is locally prepared and non-verified in Lean: the working container has no lean/lake or mathlib cache, and GitHub Actions minutes have been constrained. No CI jobs were started. The pinned Mathlib revision is 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The existing Ideal.quotientEquivAlgOfEq and its mk lemma were inspected there.

An exact arithmetic regression, docs/node_chart_local_unit_regression.py, passed 30,000 p-local cases, including units such as 2 in Z_(5) which are not global units of Z. It checks polynomial equation covariance, the original cotangent coefficient formula and quotient-identity composition modulo p^(e*v). It is not a Lean proof or a substitute for original sheaf-level gluing.

Focused checks on a compatible checkout:

    lake build RequestProject.Mumford.NodeChartUnit
    lake env lean RequestProject/Mumford/NodeChartUnitAudit.lean
    python3 docs/node_chart_local_unit_regression.py
