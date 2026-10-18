# DRR Internal Gap Register — Current (Round 32)

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Existing working branch:** `codex/drr-branch`  
**Last iteration:** Round **32**, October 13, 2026.  
**Trust status:** NO Lean compilation, executed `#print axioms`,
kernel verification, or CI this round. All newly authored
Round-32 declarations are **UNVERIFIED source-level proof
candidates**, even when they contain no `sorry`.

See the [cumulative D1–D7 bisection log](INTERNAL_BISECTION_2026-10-12.md):
it records the starting gaps, committed repairs, and ENDING
gap list **on each iteration**, now through Round 32.

## Remaining D1–D7 register

| Gap | Severity | Concrete missing proof producer |
|---|---|---|
| **D1** | **P0** | Original universal horizontal two-effective-finite-flat-Cartier moving/presentation for every line L, or a true integral vertical supported derived CUBE preserving H0/H1 and torsion. |
| **D2** | **P0** | Attach the R32 original total-quotient determinant-line order equality (now expressed in the independently chosen F/E target basis) to BOTH original E/F and F/E finite-flat supported `rowDeterminantMap` filtrations. Compute the original graded quotient-factor Koszul permutation, preserving actual nonacyclic S6 extension blocks and model comparisons; prove the TWO published `arithmeticTwoStageInsertion` maps agree. Then canonical integral CUBE/VAR, independence and geometric curve base change. The R32 basis/lattice comparison is UNCOMPILED source. |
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

## NEW Round 29: strict finite quotient maps and the explicit H1-image obstruction

The R28 bisection was limited to the image of actual
ambient H0. In R29 we do not cancel the potentially
non-surjective `H0(N)→H0(Q_EF)`. We descend a
homotopy-corrected finite-model comparison THROUGH
the ORIGINAL full degree-zero short exact row.

| R29 leaf | Result in the existing branch | Status |
|---|---|---|
| **29a** Two-order strict kernel square | Using the R24 original relative homotopy, `originalTwoOrderStrictAmbientFiniteComparison` commutes STRICTLY with the actual original double-kernel inclusion in both finite-projective degrees. It retains the original nonacyclic degree-one differential. | Source-written, uncompiled |
| **29b** Full degree-zero original quotient | The strict E/F→F/E map descends via the actual finite total `ExactRow` section to `originalTwoOrderStrictSplitQuotientMap` on **ALL** quotient degree-zero coordinates, with a strict commuting square. | Source-written, uncompiled |
| **29c** Nonacyclic Snake boundary naturality | Generic `ExactTwoTerm.connecting_natural_of_strict_squares` proves functoriality of the PINNED actual `SnakeLemma.δ'` under genuine strict short-exact two-term diagrams; specialized to the original double Cartier source/quotient map. The full integral H1 is retained, including torsion. | Source-written, uncompiled |
| **29d** Difference with forced theta/geometric transition | The strict induced quotient map and the R28 forced `theta_EF ≫ original_swap ≫ theta_FE.symm` transition agree on `ker δ_EF = im(H0 ambient→H0 Q_EF)`. The difference Δ annihilates exactly this submodule; global equality is not assumed. | Source-written, uncompiled |
| **29e** Precise remaining map | `Δ` descends through the ACTUAL first isomorphism `H0(Q_EF)/ker δ ≃ im δ⊆H1(double kernel)` to an O_K-linear map `Ω_EF:im δ_EF→H0(Q_FE)`. Source-level pointwise formula `Δ(x)=Ω_EF(δ_EF(x))` and **Ω_EF=0 iff full transition equality**. | Source-written, uncompiled |
| **29f** Torsion reduction | Because H0(Q_FE) is genuinely finite projective and torsion-free over O_K, Ω_EF vanishes on EVERY torsion element of `im δ_EF`. Conditional source theorem: if the whole connecting image is torsion, global transition equality follows. This **does not assert** that all original connecting images are torsion. | Source-written, uncompiled |
| **29g** Evaluate Ω_EF on NON-TORSION connecting classes from actual off-diagonal extension block | **Open mathematical leaf** |
| **29h** Compute integral determinant of the resulting full two-order finite quotient comparison and the real graded/Koszul supported-factor permutation | **Open mathematical leaf** |
| **29i** Prove full original published E/F-versus-F/E `arithmeticTwoStageInsertion` equality | **Open mathematical leaf** |
| **29j** Global integral CUBE/VAR and genuine geometric presentation/base-change | **Open mathematical leaf** |

**Current mathematically sharp obstruction:**

\[
\Delta(x)=\Omega_{E,F}\bigl(\delta_{E,F}(x)\bigr),
\qquad
\Omega_{E,F}:\operatorname{im}(\delta_{E,F})
   \longrightarrow H^0(Q_{F,E}(N)).
\]

Here the image lies in the full original integral H1 of
the double-Cartier kernel. Since H0(Q_FE) is torsion-free,
the torsion portion of that image contributes ZERO.
No false global H1 vanishing or original ambient
H0 surjectivity is required.

**Committed source files:** `OriginalTwoOrderStrictFiniteQuotient.lean`,
`OriginalTwoOrderConnectingNaturality.lean`,
`OriginalTwoOrderConnectingObstructionFactor.lean`,
`OriginalTwoOrderConnectingImageDefect.lean`,
`OriginalTwoOrderConnectingTorsionReduction.lean`.
The accompanying `OriginalTwoOrderStrictConnectingBisectionAudit.lean`
has **22 unexecuted `#print axioms` probes**.

**Stop line:** R29 does NOT calculate the possibly nonzero
non-torsion map Ω_EF, its integral determinant effect
or the original E/F↔F/E graded quotient-factor Koszul
permutation. It does NOT prove full DRR or the two
published insertion maps equal. All recent files
are uncompiled source candidates.

## NEW Round 30: complete connecting naturality and a square-zero quotient shear

**This materially revises the D2 critical path.** The previous
Round 29 frontier was to compute/annihilate the possibly
non-torsion map
`Ω_EF:im(δ_EF)→H0(Q_FE)`. That goal is **not**
necessary for the original determinant-line order comparison.
The actual discrepancy is a SQUARE-ZERO shear, even when
Ω is nonzero.

| R30 leaf | Actual original-source construction | Status |
|---|---|---|
| **30a** Original geometric Snake map | The REAL E/F→F/E double-kernel sheaf/S6 source interchange and the genuine total-cokernel swap satisfy complete integral Snake boundary naturality, including nonzero H1 | Source-written, uncompiled |
| **30b** Staged/direct finite-to-geometric boundary | The original staged finite connecting map, after its genuine theta_EF correction, maps to the exact original geometric S6 connecting map under the finite kernel H1 augmentation | Source-written, uncompiled |
| **30c** Finite double-kernel H1 order swap | The previously sourced original finite kernel-model comparison is natural on full H1 relative to the original double-twist sheaf swap | Source-written, uncompiled |
| **30d** Forced theta quotient boundary | The forced original integral `theta_EF ≫ Qswap ≫ theta_FE.symm` transition preserves the FULL original Snake connecting class on every total quotient H0 class, without cancelling the ambient H0 map | Source-written, uncompiled |
| **30e** Residual map target | Both strict and forced quotient transitions have the SAME induced connecting map, so the real Ω_EF has image in the **reverse** Snake kernel `ker δ_FE=im(H0 ambient→H0 Q_FE)` | Source-written, uncompiled |
| **30f** Original integral square-zero shear | `S=forced.symm ∘ (strict−forced)` maps into `ker δ_EF`, vanishes on `ker δ_EF`, and thus satisfies **`S²=0`** on the ACTUAL full original quotient H0 | Source-written, uncompiled |
| **30g** Genuine quotient invertibility | The strict finite quotient transition is exactly `forced ∘ (id+S)`; `id+S` is an integral equivalence with inverse `id−S`. Ω need not vanish | Source-written, uncompiled |
| **30h** Determinant-one shear | For finite-projective modules over the domain 𝓞 K, square-zero S has **det(id+S)=1**. [Mathematical proof](ROUND30_SQUARE_ZERO_DETERMINANT_NOTE.md): extend to number field and use a basis adapted to `im S⊆ker S`. | Mathematical proof recorded; actual Lean integral determinant-line theorem **OPEN** |
| **30i** Full published two-order determinant identity | Attach the determinant-one shear to BOTH original supported E/F/F/E determinant rows, compute the remaining graded/Koszul quotient permutation, and deduce equality of BOTH published `arithmeticTwoStageInsertion` maps | **OPEN** |
| **30j** Full geometric DRR/CUBE | Universal moving or vertical derived support, model/embedding/presentation independence, geometric base change and D3–D6 analytic/numerical comparisons | **OPEN** |

The mathematically essential new equations are

\[
\delta_{F,E}\circ T_{\mathrm{strict}}
 =
\delta_{F,E}\circ T_{\mathrm{forced}},
\qquad
S=T_{\mathrm{forced}}^{-1}
  \circ(T_{\mathrm{strict}}-T_{\mathrm{forced}}),
\qquad S^2=0.
\]

Consequently,

\[
T_{\mathrm{strict}}
=T_{\mathrm{forced}}(1+S),
\qquad (1+S)^{-1}=1-S,
\qquad \det_{\mathcal O_K}(1+S)=1
\]

where the last identity is **ordinary mathematics
documented but not yet Lean-certified** in the actual
`IntegralDeterminantData` / `LambdaLine` APIs.

**Files:** `OriginalGeometricDoubleKernelConnectingNaturality.lean`,
`OriginalFiniteGeometricConnectingComparison.lean`,
`OriginalForcedQuotientConnectingNaturality.lean`,
`OriginalTwoOrderConnectingReverseKernelDefect.lean`,
`OriginalTwoOrderSquareZeroQuotientShear.lean`,
`OriginalTwoOrderIntegralQuotientShearEquiv.lean`.
The focused `OriginalTwoOrderSquareZeroShearAudit.lean`
contains **22 UNEXECUTED axiom probes**.

**Remaining D2 stop line:** The source-written square-zero
shear/integral quotient isomorphism is not a Lean-checked
determinant-line theorem. The geometric *relative*
supported-row determinant transport, exact quotient-factor
graded/Koszul permutation and published original
two-order insertion equality remain real open
formalization problems. Neither Ω=0 nor H1=0 is claimed.

## NEW Round 31: original integral square-zero determinant lattice and quotient order transport

**This iteration source-writes the exact determinant-one
formalization leaf**. The R30 scalar-one result had been
an ordinary mathematical proof, not a Lean declaration.
R31 now commits Lean source candidates for the field
Sylvester identity, the O_K→K generic-fibre bridge,
the actual ORIGINAL `IntegralDeterminantData` scalar
and genuine integral determinant-lattice morphism.

| Leaf | Actual source endpoint | Status |
|---|---|---|
| **31a** Field square-zero determinant | `squareZero_det_one_add`: factor `s` through its TRUE field image; apply pinned `Matrix.det_one_add_mul_comm` to show `det(1+s)=1`. No false diagonalizability | SOURCE-WRITTEN, uncompiled |
| **31b** Generic fibre of real O_K shear | `baseChange_squareZero`, `baseChangeEquiv_one_add_shear`: verify the true Steinitz base-change map of the original integral equivalence is the field shear `id+s_K` | SOURCE-WRITTEN, uncompiled |
| **31c** Determinant in original data | `determinantScalar_one_add_squareZero`: prove scalar 1 in the **SAME** `IntegralDeterminantData.basis` already used by DRR, without an integral free basis | SOURCE-WRITTEN, uncompiled |
| **31d** Original supported total H0 datum | Canonical equivalence from concentrated quotient H0 to genuine S6 H0; `IntegralDeterminantData.pullback` retains the **LITERAL original determinant lattice** | SOURCE-WRITTEN, uncompiled |
| **31e** Original integral shear determinant | `originalTwoOrderSquareZeroDeterminantScalar_one`, `originalTwoOrderSquareZeroDeterminantLatticeMap_refl`: the R30 shear's **ACTUAL integral lattice map** is identity, not merely equal in Picard classes | SOURCE-WRITTEN, uncompiled |
| **31f** Strict-versus-forced quotient determinant | Use the actual forced original geometric/theta quotient map to transport the target generic basis and lattice; `determinantScalar_trans` shows strict and forced scalars agree (both 1) and `originalTwoOrderStrictForcedDeterminantLattice_agree` gives equality of genuine O_K-linear lattice maps | SOURCE-WRITTEN, uncompiled |
| **31g** Independently chosen F/E target datum | Compare the forced-transported F/E determinant basis with the separately produced `originalDoubleSupportedConcentratedDetData C F E`, including exact rank casts and nontrivial basis normalization | **OPEN** |
| **31h** Supported exact row graded comparison | Attach the same strict/forced total quotient lattice transport to BOTH original supported finite-flat E/F and F/E `rowDeterminantMap`s; prove true graded/Koszul quotient permutation with original H1 extension models | **OPEN** |
| **31i** Published two-order insertion exchange | Original `arithmeticTwoStageInsertion(E,F)` versus `(F,E)` equality under actual original source/cokernel order swaps | **OPEN** |
| **31j** Global DRR/CUBE | Integral CUBE/VAR, independent original moving or vertical support, model/embedding/presentation independence, genuine curve base change, D3–D6 inputs | **OPEN** |

New source files:
`SerreLambda/SquareZeroDeterminantCore.lean`,
`SerreLambda/SquareZeroIntegralDeterminantScalar.lean`,
`DRR/Divisor/OriginalTwoOrderSquareZeroDeterminantLattice.lean`,
`DRR/Divisor/OriginalTwoOrderStrictForcedDeterminantScalar.lean`,
`DRR/Divisor/OriginalTwoOrderStrictForcedDeterminantLattice.lean`.

The accompanying `OriginalTwoOrderSquareZeroDeterminantAudit.lean`
contains **17 UNRUN `#print axioms` probes**.
No Lean compilation or typechecking occurred.

**Important scope:** The original strict and forced quotient
LINE maps now agree as uncompiled source candidates in
the real forced-transported target determinant coordinates.
The separately chosen F/E determinant datum and the
complete supported-factor graded insertion exchange are
NOT being silently identified with those coordinates.
These remain independent D2 leaf proofs.

## NEW Round 32: independent F/E determinant basis bisection

The branch advanced independently through Round 31 before this
iteration. That work SOURCE-WROTE the determinant-one
square-zero shear theorem on the ACTUAL original
`IntegralDeterminantData` lattice, and the strict-versus-forced
total quotient LINE map equality. But its target determinant
basis was transported along the forced geometric order swap,
rather than being the INDEPENDENT originally chosen F/E basis.

**Round 32** creates
`OriginalTwoOrderIndependentTargetDeterminant.lean`:
its `originalTwoOrderForcedToIndependentTargetDeterminant`
is the genuine integral `integralDeterminantEquiv` between
those two bases on the SAME original F/E quotient O_K-module,
induced by the literal IDENTITY module equivalence.
Neither basis equality nor change-of-basis scalar one is assumed.

`originalTwoOrderStrictForcedIndependentDeterminant_agree`
then transports the Round-31 source equality into the
actual independently selected F/E determinant datum.
This is an integral map equality candidate, not a
Picard-class assertion.

**Source commits:**
`9c478dc160228f2dc8160cf487f4467e5ea97b9a`
and `eada45708b45eeb491c586d904e04f92d0f0c9a3`.
The latter contains two unexecuted axiom probes.

**Remaining D2 leaves:** (i) identify the corresponding
two original supported finite-flat ROW determinant
factorizations, (ii) compute the full graded/Koszul
quotient-factor permutation, (iii) prove the equality
of BOTH published nonacyclic two-stage insertion maps,
(iv) assemble global integral CUBE/VAR and actual
base change. D1 and D3–D7 remain open.

**Verification:** All new source candidates remain
UNCOMPILED; no Lean build, kernel check, axiom probe,
or CI was executed. The independent F/E basis
comparison has not been certified.

## Exact bounded next D2 iteration

1. Prove the original E/F and F/E finite-flat supported
   `rowDeterminantMap` transport triangles into R32's
   independently normalized F/E total quotient datum.
   Use the actual original short exact supported rows,
   not assumed quotient class identities.
2. Compute the exact graded quotient-factor Koszul
   permutation on the two genuine nonacyclic finite
   projective S6 two-stage extension models.
3. Combine those lines with the real original source-swap,
   ambient model-change comparisons and each published
   `arithmeticTwoStageInsertion` normalization.
4. Finish canonical integral CUBE/VAR and presentation,
   embedding and geometric base-change obligations,
   while D1 and D3–D6 remain independent.

## D7 verification

Round 32 source is COMMITTED but UNCOMPILED.
Two focused `#print axioms` probes remain UNEXECUTED;
no full branch build or CI occurred.
