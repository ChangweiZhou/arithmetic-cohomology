# DRR Internal Gap Register — Current

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Branch:** `codex/drr-branch`; all new commits go to this existing branch.  
**Last iteration:** **Round 24**, October 12–13, 2026.  
**Certification:** NO Lean compilation, axiom printing, or CI was run in this iteration. **Every new declaration is an UNVERIFIED Lean source candidate**, including named theorem proofs without `sorry`. Do not count a result as kernel-certified until typechecking and transitive axiom audit.

The complete [per-iteration internal bisection log](INTERNAL_BISECTION_2026-10-12.md) contains before-and-after D1–D7 gap tables for Rounds 1–24, individual source commits, source-level repair notes, and explicit verification boundaries.

## Current D1–D7 gap list — post Round 24

| Gap | Priority | Remaining concrete producer |
|---|---|---|
| **D1** | **P0** | Universal horizontal finite-flat two-Cartier divisor presentation for every original invertible L, or a true vertical supported derived CUBE preserving H0/H1 and integral torsion. |
| **D2** | **P0** | Build an actual **finite-projective filtered-quotient comparison** between the E/F and F/E original compatible insertion towers. Respect BOTH off-diagonal extension blocks and the genuine R23 3×3 S6 image diamond. Transport the R22 common supported H0 determinant exchange and compute the remaining quotient-factor **graded/Koszul permutation**. Deduce equality of the two originally published nonacyclic `arithmeticTwoStageInsertion` maps after the real double-kernel source swap. Finish canonical integral CUBE/VAR, model/embedding and presentation independence, and curve geometric base change. |
| **D3** | P1 | Global geometric dualizing H0, cup/residue Serre trace, H0 GAGA and the original S4/S6 integral determinant-lattice comparison. |
| **D4** | P1 | Genuine cohomological Quillen norms on the original determinant maps and the Bott–Chern anomaly. |
| **D5** | P1 | Exact normalization constants (including 2π), orientation and Faltings/Deligne/Jorgenson/Wentworth comparison on the same original map. |
| **D6** | P1 | Fixed-original-map numerical arithmetic Noether identity, without the known invalid universal isometry-degree bridge. |
| **D7** | P2 | Typecheck and repair all new Lean source, run transitive `#print axioms`, imports, CI and full branch integration once compilation is permitted. |

## What the current D2 implementation actually contains

**Geometric supported quotient, R19–22.** Original double-kernel sheaf inclusion and E/F source swap; real global cokernel sheaf Q_EF(N); two original finite-flat supported sheaf `ShortExact` rows sharing the same middle; original Ext LES, global H1(Q_EF)=0 and finite-projective H0(Q_EF); TWO actual integral supported H0 determinant rows and a common integral quotient H0 exchange. Principal sources:
`OriginalDoubleKernelExchange.lean`,
`OriginalDoubleSupportedBothShortExact.lean`,
`OriginalDoubleSupportedH0Projective.lean`,
`OriginalSupportedH0DeterminantExchange.lean`.

**True graded S6 source, R23.** Three original supported/total `ExactTwoTerm` sequences, real degree-one exactness, true finite-projective total-quotient S6 model, original normalized total quotient cone-to-H0 determinant comparison, the two original nested S6 image-subcomplex flags in both degrees, their actual 3×3 filtration squares, and canonical quotient-by-image chain equivalences. Principal sources:
`OriginalDoubleSupportedS6Exact.lean`,
`OriginalDoubleKernelTotalS6Exact.lean`,
`OriginalDoubleSupportedS6ModelDeterminant.lean`,
`OriginalDoubleS6ImageFiltrations.lean`,
`OriginalDoubleS6ImageQuotientComparison.lean`.

**True compatible finite TWO-STAGE insertion towers, NEW R24.**
For each order independently, start with the actual S6 finite projective model of its original double kernel. Use the existing `ExtensionModel.middleModel` twice to construct the literal first and second finite insertion stages; degree-one terms are inherited from the SAME original kernel projective term within each tower, and the original extension blocks remain. A direct total-supported finite extension is also constructed from that same kernel model.
`OriginalTwoStageFiniteTower.lean`.

**Strict original augmented source maps, NEW R24.**
The ACTUAL `ExtensionModel.finiteInjection` maps augment to the genuine original Cartier E/F source chain maps. The composed staged finite injection and the direct total-support finite injection have the SAME original double-kernel S6 augmentation in both degrees.
`OriginalTwoStageFiniteAugmentations.lean`.

**Genuine finite-projective model comparison/homotopy, NEW R24.**
A canonical projective-model comparison from the staged to the direct total-supported finite extension has a genuine original kernel-relative chain homotopy, not merely a Picard equality.
`OriginalTwoStageFiniteComparison.lean`.

**Real comparison across E/F vs F/E source models, NEW R24.**
The projective lifting of the ORIGINAL `doubleTwistDownCommutes` sheaf S6 isomorphism compares the independently chosen original E/F and F/E finite kernel models, with a chain homotopy and a full H0/H1 quasi-isomorphism. The two finite ambient insertion towers are also compared, with a true two-order kernel-square homotopy over the ORIGINAL swapped S6 inclusion.
`OriginalTwoOrderFiniteKernelComparison.lean`,
`OriginalTwoOrderFiniteTowerComparison.lean`.

**Connection to the PUBLISHED nonacyclic integral insertion maps, NEW R24.**
Use the true existing `curveInsertionToModel` for BOTH stages of the new compatible finite tower. The first and second original source/target model changes are inherited from existing `curveInsertionToModel_targetChange` and `curveInsertionToModel_modelsChange`. A tensor cancellation theorem gives a source-level equality between the staged two-step determinant map (after its normalized final model comparison) and the EXISTING `arithmeticTwoStageInsertion C E F N hN` **for each order separately**. Both ambient order models map to the SAME published `arithmeticLambdaLine(C,N)` by the previously established normalized model-comparison triangle.
`OriginalTwoStageFiniteInsertionDeterminant.lean`,
`OriginalTwoStageFinitePublishedComparison.lean`,
`OriginalTwoOrderFinitePublishedTriangle.lean`.

**Important:** The last result is NOT the E/F-versus-F/E insertion-exchange equality. Their source kernel models and original supported quotient determinant lines differ, and the remaining signed quotient-factor comparison is exactly the active D2 mathematical gap. Neither the source-level "per-order published normalization" nor the generic `FiltrationTwoTerm.filtrationSign` proves that missing geometric compatibility on its own.

## Next bounded D2 iteration — exact noncircular producer

1. Build a **quotient-compatible** map between the two R24 finite-projective towers, over the R23 ORIGINAL 3×3 image subcomplex diamond. The R24 kernel-square homotopy covers the source leg only; construct actual finite quotient projections, maps and coherent homotopies on the finite-flat supported factors.
2. Compare the two genuine finite quotient filtrations through the R22 integral `originalSupportedH0DeterminantExchange`, using the original R23 quotient-by-image chain equivalences and R23 normalized total quotient finite S6 model.
3. Calculate the **quotient-factor permutation Koszul sign** including the signed determinant convention for the NONACYCLIC ambient extension blocks, not just the compatible single-rank degree-one ledger of `OriginalSupportedKoszulRank`.
4. Prove the signed full finite-projective two-stage square. Then use R24 `originalTwoStageFiniteInsertion_eq_published` in BOTH orders and the real R24 source-swap and ambient comparison triangles to state and prove equality of the TWO original published maps.
5. Proceed to geometric presentation independence, genuine curve base change, and canonical graded integral CUBE/VAR. D1 still independently requires actual universal moving or vertical support.

**Never assume the raw original Čech cochain modules or arbitrary affine restrictions are finite projective over `𝓞 K`.** The finite-projective strictification must use the actual original extension-model constructors and finite-flat cohomology.

## Verification record

Round 24 added `RequestProject/DRR/Divisor/OriginalTwoStageFiniteStrictificationAudit.lean` containing **37 focused unexecuted `#print axioms` probes**. No build, typecheck or CI occurred. A theorem with a proof expression is not yet a Lean-certified result.

**Overall:** D1 and D2 remain P0. Round 24 narrows D2 to the finite-quotient/graded exchange BETWEEN the two ordered nonacyclic insertion towers; the rest of the integral DRR, metrics and numerical assembly remains OPEN.
