# DRR Internal Gap Register — Current (Round 25)

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Branch:** `codex/drr-branch`; existing branch, no new branch.  
**Last iteration:** Round **25**, October 12–13, 2026.  
**Trust boundary:** No Lean compilation, kernel certification, transitive
`#print axioms` execution or CI in this round. All NEW named Round-25
Lean declarations remain **UNVERIFIED source candidates** and may
require mechanical proof/API repair. A concurrent narrow checked
`ExactRowQuotientCore` extraction does **not** certify Round-25 sources.

The [cumulative internal bisection log](INTERNAL_BISECTION_2026-10-12.md)
records each iteration's starting gaps, source commits, repairs,
proposed new results, and **the remaining D1–D7 gap list at its end**.

## The seven remaining gaps

| ID | Priority | Missing mathematical producer |
|---|---|---|
| **D1** | **P0** | Universal horizontal finite-flat E,F Cartier moving/presentation for every original invertible L, or a genuinely vertical derived supported CUBE retaining H0/H1 and integral torsion. |
| **D2** | **P0** | Upgrade the actual R25 finite-projective *source-kernel AND common-total-quotient* homotopy/strict H0 diagrams to a **compatible filtered 3×3 two-term determinant diagram** across E/F and F/E, including both finite-flat supported subquotients, the original off-diagonal H1 extension blocks and chain homotopies. Prove the remaining quotient-factor **Koszul permutation sign**, identify the diagram with BOTH original nonacyclic `arithmeticTwoStageInsertion` maps, then global canonical integral CUBE/VAR, presentation/embedding independence and genuine geometric curve base change. |
| **D3** | P1 | Global original dualizing H0, cup/residue Serre trace, honest H0 GAGA and the original S4/S6 integral determinant lattice comparison. |
| **D4** | P1 | Genuine original cohomological Quillen norm and Bott–Chern anomaly comparison. |
| **D5** | P1 | Exact original-map constants, 2π conventions and orientation for Faltings/Deligne/Jorgenson/Wentworth attachment. |
| **D6** | P1 | Fixed-original-map arithmetic Noether numerical identity, avoiding the disproved universal isometry-degree bridge. |
| **D7** | P2 | Lean typecheck/repair, transitive axiom audit, branch import dependencies and CI/integration after the no-compilation restriction is lifted. |

## D2: constructed original source pieces through Round 25

**R19–22 — geometric source and cohomology.** Original sheaf
double-kernel injection E/F exchange, genuine total quotient sheaf
`Q_EF(N)`, BOTH finite-flat supported sheaf ShortExact rows with
the SAME middle, global O_K-linear H0 exact rows and
H1(Q_EF)=0, finite-projective H0(Q_EF), and an original
integral supported-H0 quotient determinant exchange. The
four supported H0 maps are identified with unchanged S6 Čech
maps. Main files:
`OriginalDoubleKernelExchange.lean`,
`OriginalDoubleSupportedBothShortExact.lean`,
`OriginalDoubleSupportedH0Projective.lean`,
`OriginalSupportedH0DeterminantExchange.lean`.

**R23 — full graded S6 SOURCE.** Both original supported
E/F and F/E filtrations plus the total double-kernel/cokernel
sequence give actual `ExactTwoTerm` original S6 complexes
in both degrees, with finite-flat H2 input. The total original
supported S6 quotient has H1=0, finite-projective H0
and an actual finite-projective two-term model, compared
to its global H0 determinant by the normalized S4/S6 cone.
The original double kernel image J and single-kernel images
B,D form a degreewise differential-stable original S6
3×3 image diamond. Quotient-by-image complexes are
canonically compared to original supported/total S6
quotient complexes. Raw Čech modules are NOT assumed
finite projective. Main files:
`OriginalDoubleSupportedS6Exact.lean`,
`OriginalDoubleKernelTotalS6Exact.lean`,
`OriginalDoubleSupportedS6ModelDeterminant.lean`,
`OriginalDoubleS6ImageFiltrations.lean`,
`OriginalDoubleS6ImageQuotientComparison.lean`.

**R24 — true finite-projective NONACYCLIC two-stage insertion.**
Starting from each actual double-kernel original S6 finite model,
`ExtensionModel.middleModel` applied twice constructs
compatible E/F and F/E finite towers, each retaining
the SAME degree-one model term within that tower and both
actual extension blocks. The finite stage injection
augments to the ORIGINAL sheaf-induced S6 maps. A
direct total-supported finite model and a staged/direct
kernel-relative homotopy are constructed. An actual
original double-twist S6 quasi-iso and projective lifting
compare the independent E/F and F/E finite kernel models
and induce a two-order finite KERNEL-square homotopy.
Each compatible tower's original geometric determinant
maps are identified (source-only) with that order's
ALREADY PUBLISHED `arithmeticTwoStageInsertion`,
using the actual source/target model-change theorems.
Both targets normalize to the SAME published S6
determinant line of N. Main files:
`OriginalTwoStageFiniteTower.lean`,
`OriginalTwoStageFiniteAugmentations.lean`,
`OriginalTwoOrderFiniteTowerComparison.lean`,
`OriginalTwoStageFinitePublishedComparison.lean`.

**R25 — NEW finite-projective QUOTIENT arm of the two-order diagram.**
The original direct total-supported finite model D
provides its exact original `ExtensionModel.finiteProjection`
to concentrated H0(Q_EF); the genuine original S6
`ExtensionModel.augmentation_projection` theorem
ties this to the TRUE N→Q_EF quotient map.
A projective-model comparison T→D transports that
genuine quotient projection to EVERY independent finite
original S6 model T of N, with an original integral
augmentation homotopy. For T_EF and T_FE the old
`projectiveModel_cmp_trans` gives a true chain
homotopy of the two TOTAL quotient routes and
a STRICT original O_K-linear H0 comparison:
`OriginalFiniteTotalQuotientProjection.lean`,
`OriginalTwoOrderFiniteQuotientSquare.lean`.

The actual E-then-F stage-final quotient map into Q_F(N),
and the opposite F-then-E map into Q_E(N), use the
ORIGINAL `ExtensionModel.finiteProjection` of their final
Cartier insertions. Both are now proven in source to factor
UP TO INTEGRAL S6 AUGMENTATION HOMOTOPY and STRICTLY on H0
through the SAME common total quotient, respectively using
the original geometric Q_EF→Q_F and Q_EF→Q_E restriction
maps:
`OriginalFiniteSupportedQuotientFactorization.lean`,
`OriginalFiniteOtherSupportedQuotientFactorization.lean`.

Finally `originalTwoOrderFiniteSupportedH0Diamond`
packages the two actual supported projections as TWO
full O_K-linear H0 identities on one original finite
E/F ambient model after transport through the
REAL two-order finite ambient comparison:
`OriginalTwoOrderFiniteSupportedH0Diamond.lean`.
The source-side R24 homotopies preserve nonzero ambient
H1/extension classes. The R25 quotient comparison is not
merely a Picard class identity or chosen scalar.

**R25 caution:** A standalone `ExactRowQuotientCore`
extraction was concurrently committed and reportedly passed
a narrowly scoped verification. That does not mean the
original Round-25 geometric finite-projective quotient
proof chain was compiled or typechecked. The R25
`OriginalTwoOrderFiniteQuotientDiamondAudit.lean`
contains **19 UNEXECUTED axiom probes**.

## Next D2 iteration — exact bounded noncircular producer

1. Combine the **R24 kernel-square homotopy** and the
   **R25 common total-quotient / supported H0 diamond**
   as a genuinely compatible **filtered finite-projective
   3×3 two-term diagram**, retaining ALL original
   degree-one off-diagonal extension classes.
2. Strictify the intermediate supported quotient maps
   between the actual finite E/F and F/E extension
   towers using the R23 original S6 image-subcomplex
   filtration and quotient-by-image chain equivalences.
   Do NOT impose projectivity of raw Čech cochains.
3. Identify the finite-model filtered determinant maps
   with R22's **original integral supported H0
   determinant exchange**, using the original quotient
   augmentations and normalized cone model changes.
4. Compute the remaining **graded/Koszul quotient-factor
   permutation** on those SAME actual integral determinant
   lattices (beyond the earlier equal degree-one rank ledger).
5. Derive the equality of the TWO published E/F and F/E
   nonacyclic `arithmeticTwoStageInsertion` maps, after the
   already-proved geometric double-kernel source swap.
   Then address canonical CUBE/VAR, universal D1 moving
   or vertical support, embedding/presentation and geometric
   curve base-change.

**Stop line:** the E/F-versus-F/E PUBLISHED
determinant map equality and canonical graded CUBE/VAR
are **NOT PROVED**. The new R25 finite quotient
H0 diagram narrows the obstruction but is not the
full signed derived determinant coherence theorem.

## Certification / integration

All R25 source changes are uncompiled by design; the 19
transitive axiom probes remain UNEXECUTED. A source file
without `sorry` is not evidence of Lean kernel certification.
D1 and D2 remain independent P0 mathematical gaps, while
D3–D6 and D7 remain open.
