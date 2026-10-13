# DRR Internal Gap Register — Current (Round 27)

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing working branch:** `codex/drr-branch`  
**Last iteration:** Round **27**, October 12–13, 2026.  
**Trust status:** NO Lean compilation, executed `#print axioms`,
kernel verification, or CI this round. All newly authored
Round-27 declarations are **UNVERIFIED source-level proof
candidates**, even when they contain no `sorry`.

See the [cumulative D1–D7 bisection log](INTERNAL_BISECTION_2026-10-12.md):
it records the starting gaps, committed repairs, and ENDING
gap list **on each iteration**, now through Round 27.

## Remaining D1–D7 register

| Gap | Severity | Concrete missing proof producer |
|---|---|---|
| **D1** | **P0** | Original universal horizontal two-effective-finite-flat-Cartier moving/presentation for every line L, or a true integral vertical supported derived CUBE preserving H0/H1 and torsion. |
| **D2** | **P0** | Establish the TWO-ORDER relation of the **forced original geometric-versus-chosen total quotient automorphisms** θ_EF and θ_FE under the real source double-twist and total-cokernel E/F swaps; calculate the corresponding determinant-line unit and supported factor **graded/Koszul permutation**. Use it to prove the exact E/F-versus-F/E equality of the TWO originally published nonacyclic `arithmeticTwoStageInsertion` maps. Then canonical integral CUBE/VAR, original presentation/embedding independence, and genuine geometric curve base change. |
| **D3** | P1 | Actual original global dualizing H0, geometric Serre residue/cup trace, H0 GAGA and original S4/S6 integral determinant lattice comparisons. |
| **D4** | P1 | Genuine original cohomological Quillen determinant norm and Bott–Chern metric anomaly. |
| **D5** | P1 | Same-map Faltings/Deligne/Jorgenson/Wentworth 2π factors, signs and orientation. |
| **D6** | P1 | Fixed-original-map numerical arithmetic Noether identity; do not invoke the known false universal isometry-degree bridge. |
| **D7** | P2 | Typecheck/repair every new source module, transitive kernel/axiom audits and full-branch import/CI integration once compilation is permitted. |

## D2 critical-path evolution

**R19–22: actual geometric quotient and finite-flat supported H0.**
The original double-kernel inclusion and E/F source
interchange, original global total quotient Q_EF(N), both
finite-flat supported short exact rows and the same total
quotient middle, real O_K-linear H0 exact rows, H1(Q_EF)=0,
finite-projective H0(Q_EF) and original supported integral
H0 determinant exchange are written in source.
Principal files: `OriginalDoubleKernelExchange.lean`,
`OriginalDoubleSupportedBothShortExact.lean`,
`OriginalDoubleSupportedH0Projective.lean`,
`OriginalSupportedH0DeterminantExchange.lean`.

**R23: actual two-term original S6 source geometry.**
THREE genuine geometric `ExactTwoTerm` supported/total
short-exact sequences, including degree-one cycle exactness;
total Q_EF finite S6 model and normalized cone comparison;
degreewise E/F and F/E original image-diamond flags and
3×3 squares; real quotient-by-image complex comparisons.
No projectivity is asserted for raw Cech terms.
Principal files: `OriginalDoubleSupportedS6Exact.lean`,
`OriginalDoubleKernelTotalS6Exact.lean`,
`OriginalDoubleS6ImageFiltrations.lean`,
`OriginalDoubleS6ImageQuotientComparison.lean`.

**R24: compatible original finite-projective insertion towers.**
The genuine `ExtensionModel.middleModel` is applied twice
from the original double-kernel finite model. E/F and F/E
independent staged finite towers retain actual nonacyclic
degree-one extension blocks. Their source-model comparison
is induced by the real double-twist S6 sheaf swap, and
their kernel-square commutes up to integral chain homotopy.
Individual-order staged determinant maps compare in source
with the PREEXISTING published
`arithmeticTwoStageInsertion`, and the ambient
normalization to the same published line is explicit.
Principal files: `OriginalTwoStageFiniteTower.lean`,
`OriginalTwoOrderFiniteTowerComparison.lean`,
`OriginalTwoStageFinitePublishedComparison.lean`.

**R25: actual quotient-side projective-model homotopies.**
The direct original double-kernel extension provides its
true finite quotient projection onto concentrated H0(Q_EF).
That projection is transported to arbitrary original
finite ambient S6 models by the existing projective model
comparison and original geometric augmentation homotopies.
Both E/F and F/E final finite-flat quotient projections
factor through this SAME total quotient; the two original
outer-supported restriction maps form an exact O_K-linear
H0 diamond, but this is not the full graded determinant
exchange. Principal files:
`OriginalFiniteTotalQuotientProjection.lean`,
`OriginalTwoOrderFiniteQuotientSquare.lean`,
`OriginalTwoOrderFiniteSupportedH0Diamond.lean`.

**R26: ACTUAL original finite-projective E/F 3×3
graded determinant filtration.** An integral splitting
of the genuine original supported H0 exact row yields
a STRICT finite total-quotient exact `ExactTwoTerm`,
retaining the real nonacyclic off-diagonal differential.
Four true finite-projective rows and degree-zero/one
`FiltrationSquare`s instantiate the old
`canonicalInsertionMap_filtration`, proving SOURCE-LEVEL
full graded/Koszul determinant coherence for ONE E/F
order. Both supported quotient legs match original
geometric S6 H0 maps. However the R26 total quotient
arrow uses a CHOSEN splitting and was not proven
identical to the original R25 GEOMETRIC quotient map.
Principal files: `OriginalSupportedS6H0Splitting.lean`,
`OriginalFiniteSplitTotalRow.lean`,
`OriginalFiniteStageGradedFiltration.lean`,
`OriginalFiniteStageGradedDeterminant.lean`.

**NEW R27: the chosen-versus-geometric finite total quotient
is controlled by a REAL integral O_K automorphism.**

1. `OriginalTwoStageStrictKernelComparison.lean`:
   correct the original staged-to-direct projective-model
   comparison by subtracting the ACTUAL R24 kernel
   homotopy. The new `strictifyByHomotopy` is a
   genuine integral two-term chain map, homotopic
   to the original, which respects the original
   double-Cartier finite kernel injection STRICTLY,
   including degree one. No H1 vanishing.
2. `OriginalTwoStageStrictTotalQuotient.lean`:
   postcompose that strict comparison with the TRUE
   original direct total-supported finiteProjection.
   The resulting map `q_strict` is integrally
   homotopic to R25's `q_geometric` and STRICTLY
   annihilates the finite double-kernel injection.
   Therefore the original R26 EXACT quotient row
   forces an explicit O_K-linear endomorphism θ
   on the SAME original H0_S6(Q_EF), with
   `q_strict = θ ∘ q_split` in full finite degree zero,
   and `q_geometric ≃ θ ∘ q_split`
   as true integral two-term chain maps.
3. `OriginalTwoStageIntegralQuotientDefectEquiv.lean`:
   generic H0/H1 quasi-isomorphism rigidity proves
   a two-term quasi-iso with bijective degree one is
   bijective degree zero. The corrected comparison's
   degree-one map is literally identity by the
   original strict kernel square, so its degree-zero
   map is an O_K-bijection. Original quotient
   exactness proves θ injective and surjective
   over O_K; `originalTwoStageTotalQuotientDefectEquiv`
   is the resulting actual integral linear equivalence.
   Do NOT substitute θ=identity.
4. `OriginalFiniteGeometricQuotientFiltration.lean`:
   transport BOTH the original finite TOTAL quotient
   row and the SUPPORTED quotient row by this SAME θ.
   Generic `ExactRow.transportQuotient`,
   `transportMiddle` and
   `FiltrationSquare.transportTotalQuotient`
   show original exactness and BOTH degreewise
   filtration squares survive. The new finite
   total quotient arrow is the actual
   homotopy-strict original geometric q_strict;
   the original nonacyclic degree-one block
   and kernel injection remain UNCHANGED.
   Transporting only the total arrow, without
   conjugating the supported row, would be wrong.
5. `OriginalFiniteGeometricGradedDeterminant.lean`:
   re-instantiates the OLD proved
   `canonicalInsertionMap_filtration` on that
   geometrically corrected TRUE finite-projective
   E/F 3×3. The resulting integral determinant
   equality retains the inverse degree-one
   determinant and Koszul sign for ONE order.
   No E/F-vs-F/E comparison is asserted.
6. `OriginalFiniteGeometricDeterminantDefect.lean`:
   form the RATIO of the two true supported
   `rowDeterminantMap` equivalences from the
   original R26 supported row and the θ-transported
   original R27 row. This is an ACTUAL O_K-linear
   automorphism of the SAME original total
   determinant lattice, with an exact triangle.
   The new scalar `s_geo/s_split` is the explicit
   ratio of their two genuine nonzero integral
   exact-row determinant scalars; its coordinate
   theorem identifies this scalar on every
   original lattice element. It is not
   presumed equal to 1 and is NOT a free
   "coherence factor".
7. `OriginalFiniteGeometricQuotientDefectAudit.lean`
   contains **36 unexecuted transitive `#print axioms`
   probes**. Source-only static repair commits
   corrected orientations in the general rigidity
   proof; NO Lean compilation or kernel audit.

**Concurrent verification note:** Another contributor
landed a narrow `ExactRowSplitCore` check in commit
`59bf6cc6906ba`, separate from the R27 source.
It does NOT certify any of the new original geometric
quotient/graded comparison declarations.

## Exact bounded next D2 iteration

1. Construct the **OPPOSITE F/E forced quotient θ_FE**
   with its own original geometric finite total
   quotient, then compare it with θ_EF under
   the REAL original double-kernel sheaf swap and
   `Q_EF(N)≅Q_FE(N)` cokernel order-change, using the
   R24 finite kernel/ambient homotopies and the R25
   actual common-total-quotient H0 diamond.
2. Compute how the TWO actual supported
   determinant-line defect automorphisms transform
   under that order swap, using the R22 supported
   integral determinant exchange. Do NOT impose
   `det theta = 1` or discard the correction
   without the required integral module-map proof.
3. Calculate the exact original **graded quotient-factor
   Koszul permutation**, using both geometrically
   corrected finite 3×3 determinant diagrams and
   their unchanged original nonacyclic degree-one
   extension blocks.
4. Combine that signed identity with the R24 actual
   double-kernel source map and individual-order
   `originalTwoStageFiniteInsertion_eq_published`
   to prove the equality of the TWO original published
   `arithmeticTwoStageInsertion` maps.
5. Only afterward complete canonical integral
   CUBE/VAR, universal D1 moving or derived
   vertical support, embedding/presentation
   independence and genuine curve base change.
   D3–D6 analytic and numerical assembly remain.

**Stop line:** R27 addresses the *single-order*
chosen-split-versus-true-geometric total quotient
issue, not the remaining relative θ_EF/θ_FE
determinants and **two-order** graded Koszul
permutation. These remain genuine mathematical
gaps, separate from deferred D7 certification.

## D7 verification

R27 files are committed but **UNCOMPILED**; no
`#print axioms` execution, project build or CI.
The new 36-probe audit is for future use when
the explicit no-compilation restriction is lifted.
