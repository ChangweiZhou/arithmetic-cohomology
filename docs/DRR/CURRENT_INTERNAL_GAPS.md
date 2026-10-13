# DRR Internal Gap Register — Current

**Project:** `ChangweiZhou/arithmetic-cohomology`  
**Working branch:** `codex/drr-branch` (no branch creation)  
**Last completed D2 iteration:** Round **23**, October 12–13, 2026  
**Compilation rule:** NO Lean compilation in this series. All new source theorems are
**UNVERIFIED Lean source candidates**, regardless of whether they contain
explicit `sorry`. Do not describe them as kernel-certified.

See [the cumulative bisection log](INTERNAL_BISECTION_2026-10-12.md)
for the full per-iteration progress, commits, and before/after gap lists.

## Current seven-gap register

| ID | Severity | Current mathematical producer missing |
|---|---|---|
| **D1** | P0 | Genuine universal horizontal finite-flat Cartier presentation for every original line bundle L, or a supported vertical derived CUBE that carries H0/H1 and torsion. |
| **D2** | P0 | Strictify the TRUE original graded S6 three-by-three image-subcomplex diamond onto compatible finite-projective two-term models, with maps and homotopies into the unchanged original S6 models. Prove the quotient-factor Koszul permutation sign and identify the resulting graded determinant diagram with BOTH originally constructed nonacyclic `arithmeticTwoStageInsertion` maps. Then finish canonical integral CUBE/VAR, presentation/embedding independence, and genuine geometric curve base change. |
| **D3** | P1 | Globalize original dualizing H0 geometry, Serre residue/cup pairing, actual H0 GAGA and original S6 determinant-lattice comparison. |
| **D4** | P1 | Attach original analytic Quillen norms and Bott–Chern anomaly to the SAME actual cohomological determinant map. |
| **D5** | P1 | Reconcile exact Faltings/Deligne/Jorgenson/Wentworth constants, orientation and 2π factors on that SAME map. |
| **D6** | P1 | Derive fixed-original-map numerical arithmetic Noether, never invoking the disproved universal isometry-degree bridge. A concurrent scoped-interface commit is not this endpoint. |
| **D7** | P2 | Typecheck/repair sources, run complete transitive `#print axioms`, check imports/CI/integration once compilation is permitted. |

## D2 narrowed bisection frontier

### Already written as original source candidates (NOT compiled)

1. **Sheaf geometry.** Original double-kernel inclusion and E/F source-swap; actual global total cokernel `Q_EF(N)`; actual original finite-flat supported quotient sheaves and BOTH short-exact sheaf filtrations with the SAME middle `Q_EF(N)`. Main modules:
   `OriginalDoubleKernelExchange.lean`,
   `OriginalDoubleSupportedShortExact.lean`,
   `OriginalDoubleSupportedBothShortExact.lean`.

2. **Sheaf / S6 cohomology.** Actual global R-linear H0 exact rows and H1(Q_EF)=0; H0(Q_EF) finite projective; both original supported-H0 determinant rows and geometric integral H0 exchange:
   `OriginalDoubleSupportedH0Projective.lean`,
   `OriginalDoubleSupportedBothH0Rows.lean`,
   `OriginalSupportedH0DeterminantExchange.lean`.

3. **Actual full S6 quotient diagrams, R23.** THREE original `ExactTwoTerm` sequences: the two finite-flat supported filtration rows and the total double-kernel-to-cokernel sequence; H2 of the first sheaf is discharged via original quasicoherence / finite-flat supported vanishing. Both degrees of the original S6 maps remain present:
   `OriginalDoubleSupportedS6Exact.lean`,
   `OriginalDoubleKernelTotalS6Exact.lean`.

4. **Actual S6 total quotient finite model, R23.** H1 of the TRUE S6 total quotient vanishes by degreewise exactness (not by assuming Q_EF is locally rank one); the already established finite-projective H0 gives a true finite-projective original total S6 model:
   `OriginalDoubleSupportedS6H1.lean`,
   `OriginalDoubleSupportedS6FiniteModel.lean`.
   The normalized comparison to geometric H0 uses the existing cone determinant machinery and remains model-independent:
   `OriginalDoubleSupportedS6ModelDeterminant.lean`.

5. **True original S6 three-by-three SOURCE flags, R23.**
   J = image of actual E+F double inclusion; B = image of actual F single insertion; D = image of actual E single insertion, in BOTH S6 degrees. The old source exchange proves J ≤ B and J ≤ D, and all three are differential-stable. Generic `SubcomplexFiltration.square0/square1` is now instantiated with both actual original flags:
   `OriginalDoubleS6ImageDiamond.lean`,
   `OriginalDoubleS6ImageFiltrations.lean`.

6. **Identification of the raw image quotients, R23.**
   Using true `ExactRow` kernel/range equality and pinned
   `LinearMap.quotKerEquivOfSurjective`, quotienting original ambient S6 by its actual E/F/double insertion image is naturally chain-isomorphic to each corresponding original supported or total-quotient S6 complex:
   `OriginalDoubleS6ImageQuotientComparison.lean`.

7. **Partial Koszul computation, R23.**
   True geometric exact H0 rows provide quotient-rank additivity in both E/F and F/E orders. For a compatible finite extension tower retaining a common degree-one kernel model rank r, the *degree-one* Koszul factors have the same total exponent r·rank(H0 Q_EF) in both orders:
   `OriginalSupportedKoszulRank.lean`.
   **This is not the quotient-factor permutation sign and not the published double-insertion equality.**

### The next NONCIRCULAR finite-projective strictification producer

- Choose a compatible finite projective model of the **original double kernel** S6 complex, not an abstract quotient.
- Build a commuting THREE-BY-THREE finite-model square from both original sheaf/source `ExactTwoTerm` diagrams and the true raw-image quotients, including the original extension/off-diagonal differentials. The raw Cech modules are generally NOT finite projective; NEVER construct `IntegralDeterminantData` for them by unsupported finiteness.
- Supply genuine two-term augmentation maps and HOMOTOPIES to the PREEXISTING original `commonCechFiniteModel`s of N, N(-E), N(-F), N(-F)(-E), and the R23 finite model of Q_EF.
- Only then instantiate the preexisting `SubcomplexFiltration.canonicalInsertion_coherent` / `FiltrationTwoTerm.filtrationSign` at the finite projective level and prove the two original `arithmeticTwoStageInsertion` maps commute after the real original source/quotient swaps.
- Check the remaining quotient-factor **graded permutation/Koszul** convention on the same integral determinant lattices. Class-level or geometric-H0 exchange does not suffice.

## Verification record

Round 23 added `OriginalDoubleS6GradedDiagramAudit.lean` with focused
**UNEXECUTED** transitive axiom probes. No build was run or requested.
Every new module/claim remains provisional pending Lean elaboration and
kernel checks.

**Status:** D1 and D2 remain P0. Geometric S6 source squares and
supported quotient determinants are substantially modeled, but the
complete canonical graded integral DRR comparison is still OPEN.
