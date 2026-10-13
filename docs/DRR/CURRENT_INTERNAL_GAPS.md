# DRR Internal Gap Register — Current (Round 28)

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing working branch:** `codex/drr-branch`  
**Last iteration:** Round **28**, October 13, 2026.  
**Trust status:** NO Lean compilation, executed `#print axioms`,
kernel verification, or CI this round. All newly authored
Round-28 declarations are **UNVERIFIED source-level proof
candidates**, even when they contain no `sorry`.

See the [cumulative D1–D7 bisection log](INTERNAL_BISECTION_2026-10-12.md):
it records the starting gaps, committed repairs, and ENDING
gap list **on each iteration**, now through Round 28.

## Remaining D1–D7 register

| Gap | Severity | Concrete missing proof producer |
|---|---|---|
| **D1** | **P0** | Original universal horizontal two-effective-finite-flat-Cartier moving/presentation for every line L, or a true integral vertical supported derived CUBE preserving H0/H1 and torsion. |
| **D2** | **P0** | Extend the original R28 forced reversible integral θ_EF–geometric swap–θ_FE⁻¹ quotient transition from the **actual ambient H0-image** to a compatible finite-projective *degreewise/filtered* two-order comparison, respecting the precise Snake connecting map δ:H0(Q_EF)→H1(double kernel). Compare its determinant with both original supported row determinant maps and prove the full quotient-factor graded/Koszul permutation and equality of both PUBLISHED nonacyclic `arithmeticTwoStageInsertion` maps. Finish global integral CUBE/VAR, model/presentation/embedding independence and genuine curve geometric base change. |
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

## NEW Round 28: leaf-level bisection outcomes

R28 moves the quotient-order question from an unspecified
`theta_EF/theta_FE` comparison to concrete source-level
statements and an EXACT nonacyclic obstruction. All newly
listed theorems are **UNCOMPILED Lean source candidates**.

| D2 leaf | R28 source outcome | Main module |
|---|---|---|
| **28a** Original total cokernel E/F↔F/E | Source-written genuine sheaf-induced original S6 H0 O_K-linear equivalence and concentrated quotient order map | `OriginalDoubleQuotientOrderH0.lean` |
| **28b** Original finite ambient quotient H0 naturality | Source-written commuting E/F-vs-F/E quotient square for two actual original finite S6 models, using original augmentation HOMOTOPIES, not raw cochain equality | `OriginalTwoOrderGeometricTotalH0.lean` |
| **28c** Compare θ_EF and θ_FE | Source-written correct intertwinement `swap∘θ_EF∘qsplit_EF = θ_FE∘qsplit_FE∘u` on **all genuine ambient H0 cycles** | `OriginalTwoOrderThetaIntertwining.lean` |
| **28d** Integral chosen-coordinate transition | Source-written forced `θ_EF ≫ geometric_swap ≫ θ_FE.symm` as an O_K-linear equivalence, with actual finite H0-square | `OriginalTwoOrderSplitQuotientTransition.lean` |
| **28e** Surjectivity/extension obstruction | Source-written `range(H0 ambient→H0 Q) = ker(δ:H0 Q→H1 double kernel)` using PINNED SnakeLemma; **δ need not vanish** | `OriginalFiniteTotalH0ConnectingObstruction.lean` |
| **28f** Reverse geometric order swap | Source-written sheaf/full-S6/H0 involution using epic cokernel universality; reverse forced chosen-coordinate transition is its genuine inverse | `OriginalDoubleQuotientOrderInvolution.lean`, `OriginalTwoOrderSplitTransitionInvolution.lean` |
| **28g** Finite **degreewise** comparison | **OPEN** — extend the H0 compatibility to all finite quotient coordinates via the nonacyclic connecting/extension class, without asserting false H0 surjectivity | — |
| **28h** Signed determinant permutation | **OPEN** — determine the integral determinant of the forced transition relative to both supported row maps and the full quotient-factor graded Koszul sign | — |
| **28i** Published two-order insertion equality | **OPEN** — integrate real source swap, both published per-order normalizations and signed quotient transition | — |
| **28j** Global CUBE/VAR | **OPEN** — original universal moving/vertical support, presentation/embedding independence, geometric curve base change | — |

The critical mathematical restriction is

\[
\operatorname{im}\bigl(H^0(N)\to H^0(Q_{E,F}(N))\bigr)
 =\ker\bigl(\delta:H^0(Q_{E,F}(N))
 \to H^1(N(-F)(-E))\bigr).
\]

Thus equality after the ambient H0 projection CANNOT
legitimately be canceled to obtain global θ conjugacy
without proving δ=0. This is a REAL extension-class
obstruction, independent of deferred Lean typechecking.

The source audit `OriginalTwoOrderQuotientBisectionAudit.lean`
has **26 UNEXECUTED** transitive `#print axioms` probes.
It is not a certification report.

## Exact bounded next D2 iteration

1. Start from the R28 TRUE geometric Q_EF↔Q_FE order-swap,
   the now forced reversible chosen-coordinate transition,
   and its compatibility on genuine ambient H0.
   Construct a *degreewise integral finite-projective
   comparison* of the two filtered two-term models which
   also carries the original Snake connecting map into
   H1(double kernel). Do not cancel a possibly non-surjective
   ambient H0 projection.
2. Identify the resulting full quotient-factor transport
   with the two actual original supported determinant rows.
   Compute its integral determinant correction relative
   to the R27 theta_EF and theta_FE row scalars, and the
   ORIGINAL graded/Koszul quotient permutation.
3. Combine the signed filtration theorem with the
   independently sourced actual source swap and R24
   per-order published `arithmeticTwoStageInsertion`
   comparisons; prove the two ORIGINAL published
   maps agree after all source/quotient reordering.
4. Then complete global canonical integral CUBE/VAR,
   geometric base change, model/embedding/presentation
   independence and D1 universal moving/vertical
   supported derived extension. D3–D6 remain open.

**Stop line:** The R28 geometric order-swap,
finite-H0 naturality, theta intertwinement,
forced reversible quotient transition and exact Snake
obstruction are source-written. They DO NOT
establish an integral degreewise filtered
comparison or compute its quotient-factor
graded determinant permutation. The original
published E/F-versus-F/E nonacyclic insertion
equality and full DRR/CUBE remain OPEN.

## D7 verification

All new R28 modules remain **UNCOMPILED**, with
26 focused unexecuted axiom probes. No Lean
kernel acceptance, project build or CI was
performed under the standing no-compilation
instruction. No claim of verified closure is made.
