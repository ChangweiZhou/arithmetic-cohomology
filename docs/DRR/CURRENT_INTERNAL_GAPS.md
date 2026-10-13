# DRR Internal Gap Register — Current (Round 26)

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing branch:** `codex/drr-branch`  
**Last iteration:** Round **26**, October 12–13, 2026.  
**Certification:** NO Lean compilation, CI or transitive `#print axioms`
execution in this round. Every new Lean theorem is a
**COMMITTED, UNVERIFIED SOURCE CANDIDATE**, including proofs
without `sorry`. Narrow independent core checks from
another branch contributor do not certify this new source chain.

The [cumulative bisection log](INTERNAL_BISECTION_2026-10-12.md)
keeps the **starting and ending D1–D7 gaps in every iteration**,
with source commits, source repairs and verification boundaries.

## Current gap list — after Round 26

| Gap | Priority | Remaining mathematical producer |
|---|---|---|
| **D1** | **P0** | Prove universal horizontal finite-flat Cartier two-divisor moving/presentation for every original invertible L, or a genuine vertical derived supported CUBE preserving integral H0/H1/torsion. |
| **D2** | **P0** | Show the new R26 **CHOSEN-split** finite total quotient projection is compatible with the independent R25 **ORIGINAL GEOMETRIC** total finite quotient projection by a real integral chain homotopy preserving the off-diagonal H1 blocks. Transport the newly constructed finite-projective graded 3×3 filtration through BOTH original E/F↔F/E double-kernel and total-cokernel order swaps. Prove the exact supported quotient-factor Koszul permutation and equality of the TWO originally published nonacyclic `arithmeticTwoStageInsertion` maps. Finish integral canonical CUBE/VAR, model/presentation/embedding independence and actual geometric curve base-change. |
| **D3** | P1 | Original global dualizing H0, genuine residue/cup Serre trace, H0 GAGA and original S4/S6 integral determinant-lattice comparison. |
| **D4** | P1 | Genuine original Quillen cohomological determinant norm and Bott–Chern anomaly. |
| **D5** | P1 | Precise 2π, orientation, sign and Deligne/Faltings/Jorgenson/Wentworth constants on the same original map. |
| **D6** | P1 | Fixed-original-map numerical arithmetic Noether identity; do NOT use the invalid universal isometry-degree bridge. |
| **D7** | P2 | Typecheck/repair all recent Lean source, execute transitive axiom audit, dependencies/CI and whole-branch integration once compilation is allowed. |

## D2 bisection ledger — geometric through finite/projective

**R19–22 — true original supported geometry.** Original double-kernel
sheaf/S6 exchange; common global total quotient Q_EF(N); two original
finite-flat supported sheaf short exact filtrations on that literal
middle; real O_K-linear supported H0 exact rows, H1(Q_EF)=0, finite
projectivity of H0(Q_EF) and integral supported H0 determinant
exchange. These are source-written results.
Files include `OriginalDoubleKernelExchange.lean`,
`OriginalDoubleSupportedBothShortExact.lean`,
`OriginalDoubleSupportedH0Projective.lean`, and
`OriginalSupportedH0DeterminantExchange.lean`.

**R23 — real nonacyclic original S6 graded source.** Both original
supported quotient S6 `ExactTwoTerm` rows AND the double-kernel to
Q_EF total S6 exact row, with actual degree-one exactness,
original S6 total-quotient finite-projective model and normalized
cone comparison. A genuine original E/F/F/E double-kernel image
diamond J≤B,D in BOTH S6 degrees, 3×3 raw-S6 filtration squares
and quotient-by-image complex equivalences were sourced. The raw
Čech terms were NOT assumed projective.
Files include `OriginalDoubleSupportedS6Exact.lean`,
`OriginalDoubleKernelTotalS6Exact.lean`,
`OriginalDoubleS6ImageFiltrations.lean` and
`OriginalDoubleS6ImageQuotientComparison.lean`.

**R24 — actual finite-projective two-stage extensions.**
Apply the genuine `ExtensionModel.middleModel` TWICE, starting with
the true original double kernel S6 finite model, to obtain
compatible E/F and F/E ordered nonacyclic finite-projective
insertion towers; both retain off-diagonal H1 extension blocks.
The finite-stage injections augment to the real original
double-kernel S6 source maps. The independently chosen order
kernel models are compared via the real geometric
double-twist isomorphism and a chain homotopy; the ambient
towers have a kernel-square homotopy and a common published
ambient determinant normalization. Each order's compatible
finite two-stage determinant is compared in source to the
existing published `arithmeticTwoStageInsertion`.
Files include `OriginalTwoStageFiniteTower.lean`,
`OriginalTwoOrderFiniteTowerComparison.lean` and
`OriginalTwoStageFinitePublishedComparison.lean`.

**R25 — actual finite-projective QUOTIENT-SIDE homotopies.**
The original direct total-supported finite extension has a
genuine finite quotient projection to concentrated H0(Q_EF).
The projective-model comparison transports it to any finite
projective original ambient model of N, with an integral
augmentation homotopy to the SAME original geometric
S6 N→Q_EF map. The E/F and F/E ambient finite quotient
projections agree up to a genuine chain homotopy and strictly
on H0. BOTH stage-final finite-flat supported quotient maps
(Q_F for E/F and Q_E for F/E) factor through that SAME
geometric total quotient with original S6 augmentation
homotopies and strict O_K-linear H0 compatibility.
`originalTwoOrderFiniteSupportedH0Diamond` packages
these two full integral H0 maps. This is still NOT a
full graded determinant comparison.
Files include `OriginalFiniteTotalQuotientProjection.lean`,
`OriginalTwoOrderFiniteQuotientSquare.lean`,
`OriginalFiniteSupportedQuotientFactorization.lean`,
`OriginalFiniteOtherSupportedQuotientFactorization.lean` and
`OriginalTwoOrderFiniteSupportedH0Diamond.lean`.

**NEW R26 — the first genuine finite-projective 3×3 graded
determinant filtration on original E/F.**

1. `OriginalSupportedS6H0Splitting.lean` constructs the TRUE
   original E/F and F/E supported quotient
   `H0_S6(Q_E)×H0_S6(Q_F) ≃ H0_S6(Q_EF)`
   and reverse-order product equivalences, from the
   original exact cohomology rows and projectivity of
   finite-flat support. Their FIRST and LAST maps
   are identified with the real geometric S6 supported
   injection/projection, not assumed class-level maps.
   Their composition compares both original finite-flat
   supported product coordinates via one total Q_EF.
   **The splittings are chosen, not canonical.**
2. `OriginalFiniteSplitTotalRow.lean` takes the
   ACTUAL projective staged ambient degree-zero term
   `(M_A.P0 × H0(Q_E)) × H0(Q_F)`, extracts the
   true stage quotient coordinates, and composes with
   the geometric integral H0 splitting to obtain a
   STRICT finite-projective total quotient map to
   concentrated H0(Q_EF). Its kernel in degree zero
   is proven equal to the actual composite kernel
   injection `M_A.P0→M_D.P0`, and the degree-one
   row is identity on the SAME genuine `M_A.P1`,
   with empty quotient. Thus
   `originalFiniteStageTotalExact` is an ACTUAL
   `ExactTwoTerm` of finite-projective modules,
   preserving the full original nonacyclic
   off-diagonal extension differential.
3. `OriginalFiniteStageGradedFiltration.lean`
   constructs the FOUR original E/F finite
   `ExactTwoTerm` sequences: first E stage, second
   F stage, total E+F, and the genuine concentrated
   original geometric supported H0 filtration.
   It proves the ACTUAL two `FiltrationSquare`s
   in both finite degrees and identifies its
   first and second finite kernel injections with
   the ones in the original S6 tower.
4. `OriginalFiniteStageGradedDeterminant.lean`
   instantiates the ALREADY PROVED generic
   `canonicalInsertionMap_filtration` on this
   real original finite-projective 3×3 diagram.
   This source theorem is an equality of the
   FULL graded two-term integral determinant
   insertion compositions **WITHIN ONE E/F ORDER**,
   including the inverse degree-one determinant
   and its Koszul sign, with all projectivity
   hypotheses derived from the actual geometric
   quotient support/finite tower.
5. `OriginalFiniteStageGeometricRowAgreement.lean`
   proves the new finite quotient row's first
   and last maps match exactly the ORIGINAL
   geometric S6 supported H0 maps. It also
   identifies the two actual finite-stage quotient
   legs with the same integral supported H0 maps,
   on the FULL finite degree-zero carriers.

**Critical distinction / next producer:** R26 has
a real finite-projective 3×3 determinant diagram for
one order, but its total quotient map is determined
by a CHOSEN split of the geometric H0 row. R25's
separately constructed total quotient projection
is induced by the ACTUAL original geometric sheaf
map N→Q_EF, via a projective model comparison.
Their equality or chain homotopy, particularly
where the ambient H1 and the original extension
blocks are NONZERO, is NOT automatic from H0
compatibility. This is the immediate D2 issue.

## Next bounded iteration

- Compare `originalFiniteStageTotalQuotientMap` and
  `originalFiniteTotalQuotientProjection` **over the same**
  original finite E/F ambient projective complex, by an
  actual integral chain homotopy, or identify the exact
  extension-class obstruction if it does not vanish.
  Do not infer chain homotopy merely from H0 equality.
- Transport the genuine finite E/F filtration across
  the original R24 E/F↔F/E kernel-source model swap,
  R20 Q_EF↔Q_FE total-cokernel swap, and R25
  common-total-quotient comparison, preserving
  both original off-diagonal differential blocks.
- Normalize the two supported quotient determinant
  filtrations against the R22 geometric
  `originalSupportedH0DeterminantExchange`.
  Calculate the exact **quotient-factor graded Koszul
  permutation** between the two orders on actual
  O_K determinant lattices.
- Use the R24 individual-order published map
  normalization and the proven ambient/source model
  homotopies to derive the equality of the TWO original
  nonacyclic `arithmeticTwoStageInsertion` maps.
  Only then address canonical graded integral CUBE/VAR,
  presentation and embedding independence,
  true curve base change and D1 moving/vertical support.

## Certification

Round 26 supplies 28 new `#print axioms` probes in
`OriginalFiniteStageGradedFiltrationAudit.lean`,
**UNEXECUTED**. The new proofs are committed but
UNCOMPILED; no Lean kernel acceptance, transitive
axiom certification or full CI was performed.

**Status:** D1 and D2 remain P0. The E/F one-order
finite-projective graded filtration is now SOURCE-WRITTEN,
but the true original two-order signed integral DRR
insertion exchange, CUBE/VAR, metrics and numerical
assembly remain OPEN.
