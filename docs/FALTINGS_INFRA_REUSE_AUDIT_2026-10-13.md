# Faltings ← main/DRR infrastructure reuse audit — 2026-10-13

## Immediate correction

**STOP implementing general intersection theory, Cartier double-ideal algebra,
S6 two-term determinant filtrations, exact-sequence diagrams or residue weights
inside the Faltings branch until a corresponding existing main/DRR producer
has been searched and its type signature inspected.**

The earlier reverse-bisection plan significantly overstated how much *new*
mathematical infrastructure is required and overstated the predictive value
of iterations 73–108, many of which are uncompiled source candidates.

## Exact audited branch snapshots

- Faltings: `35645609d2f06d3a3ddfc9b4d66a09d180478383` (prior to this audit).
- Main: `ebf5dd54181dd79c9b51484058c8e41057255f02`; Faltings was 63 commits behind main, 925 ahead,
  so **not** a fast-forward merge; 300 paths differ in the compare result.
- DRR: `b08795abfade68d08201b2db09e574855682fc88`; this is a divergent donor branch, not automatically
  importable from Faltings. In the recursive trees there were **169**
  `RequestProject/DRR/Divisor/` files on DRR versus **50** on Faltings.
  There are **38** `RequestProject/DRR/InsertionMaps/` files on DRR versus
  **27** on Faltings. Raw file count is not a theorem acceptance count.

## Exact donor-first mapping

| Previously described Faltings obligation | Already existing donor / exact declaration | Reuse decision and true remaining adapter |
|---|---|---|
| Finite local Cartier intersection multiplicity and frame independence | Main and Faltings already have `ForwardResidueCorrectedCartier`, `ForwardCartierIdealAtlas`, `ForwardGeometricCartierPairing`, `ForwardTransverseCartierIntersection`. Main includes `finiteCartierIntersectionLength_eq_one_of_transverse`, `surfacePointResidueLog_base_norm` and `schemeFiniteResidueIntersection_eq_base_norm`. | **REUSE** existing multiplicity/weights/additivity. Only adapt the original H×V vertical fibre stalk quotient and eliminate its conditional germ/comap hypothesis; do not define another pairing or local length. Some files differ bytewise between branches: examine diffs rather than replace wholesale. |
| Base-change closed immersion and actual native stalk kernel | Faltings itself now has narrowly checked-at-source `ClosedImmersionStalkKernel`, `OriginalVerticalFibreStalkKernel`, `OriginalVerticalFibreStalkIdeal`, `ClosedImmersionAffineOpenStalkKernel`, `IdealSheafAffinePullbackKernel`. | **REUSE as-is**. Next smallest genuinely missing join is `originalHorizontalVertical_stalkComapCompatibility`, using affine-open germ naturality and actual `E.ι` morphism. Current `OriginalHorizontalVerticalStalkComapCriterion` is an iff reduction, not the proof. |
| Rebuild the two original Cartier inclusion/quotient sheaf rows | DRR donor `OriginalDoubleSupportedShortExact.originalDoubleSupportedShortExact` and `OriginalDoubleSupportedBothShortExact.originalDoubleSupportedOtherShortExact` (same geometric middle total quotient). | **DON'T REBUILD**. Transfer the relevant checked dependency closure and adapt original geometric point divisors on the complex fibre; DRR's `RelEffCartierDivisor C.f` is a finite-flat **arithmetic horizontal** divisor, not automatically a vertical component or an arbitrary `O(p)` complex-fibre divisor over number-field base. |
| Rebuild the two insertion-related Čech/S6 exact complexes | DRR donor `OriginalDoubleSupportedS6Exact.originalDoubleSupportedS6Exact`, `originalDoubleOtherSupportedS6Exact`; `OriginalDoubleS6ImageQuotientComparison.originalDoubleS6ImageQuotientMap_isQuasiIso`. | **DON'T REBUILD**. Verify donor code, then instantiate/bridge original curve/line and quotient sheaf carriers. Some source headers explicitly mark these uncompiled. |
| Rebuild nonacyclic determinant/cohomology machinery, signs and supported total quotient | DRR donor `OriginalDoubleSupportedS6FiniteModel`, `OriginalDoubleSupportedS6ModelDeterminant`, `OriginalFiniteStageGradedDeterminant.originalFiniteStageCanonicalGradedFiltration`, `OriginalFiniteGeometricGradedDeterminant.originalFiniteGeometricCanonicalGradedFiltration`. The actual source notes retain H¹ and torsion. | **DON'T REBUILD**. The remaining real gap is comparison of the two original geometric supported maps with the integral normalized determinant map **including the automorphism/defect θ and Koszul sign**; donor's own comments explicitly say final E/F-vs-F/E insertion is not finished. Focus here after adapter/verification. |
| Rebuild double Cartier kernel commutation and ideal tensor exchange | DRR donor `OriginalDoubleIdealMultiplication.originalDoubleIdealAction_exchange`, `originalDoubleIdealActionSheaf_exchange`; `OriginalDoubleKernelExchange.originalDoubleKernelSheafInsertion_exchange` and `originalDoubleKernelS6Cech_exchange`; `DoubleTwistNormalizedSwap`. | **DON'T REBUILD**. Adapt exact sheaf carriers and scalar normalization. Duplicating `I₁I₂` local tensor laws is low value; proof of a separate geometric incidence quotient flatness over `Sym²` still remains. |
| Rebuild arithmetic two/three stage insertion | DRR donor `OrderedArithmeticInsertion.arithmeticTwoStageInsertion`, `arithmeticThreeStageInsertion_associator`; `DoubleTwistDeterminantTransport.arithmeticDoubleTwistLambdaEquiv`. | **DON'T REBUILD**. Compare with the *same* original Faltings determinant insertion on the arithmetic surface and its Green point-fibre norms. Associativity alone does not establish E/F swap. |
| Rebuild relative horizontal RR / CUBE intersection identities | DRR donor `HorizontalCube/RelativeRR.relativeRR_of_horizontalPresentation`, `relativeRR_tensor_of_horizontalPresentation` and other conditional RR consumers. | **REUSE**, subject to hypotheses: a horizontal signed presentation is not yet an arbitrary original arithmetic divisor decomposition; normalization/Mumford and vertical/infinite RR increments stay open. |
| Rebuild original symmetric quotient local invariant rings | Faltings already constructs `...FixedPrincipalEqualizer`, `...FixedCrossChartNaturality`, `...GluedChartIntersection` as source candidates. | **DON'T REBUILD DRR Cartier algebra** as a substitute for the finite-group quotient sheaf; the genuine remaining local-to-global problem is `O_Q(W) ≃ O_B(q⁻¹W)^τ` on **arbitrary** quotient opens. |
| Conclude degree two from doubled point support | Faltings already has ordered `OriginalOrderedUniversalFiniteFlatDegreeTwo`, schematic image `...IncidenceFinite` and `...IncidenceExactFibre` source candidates. | **NEW SPECIFIC GAP** is scheme-theoretic descent of the original product ideal and locally free rank 2 for *the descended* `Z→Q`, including collision. DRR sheaf double insertion may help, but finite + two topological points is not flatness/rank. |

## Integration boundaries (do not conceal them)

1. DRR's `ProjectiveFlatRelativeCurve`/`LCIProjectiveFlatRelativeCurve`,
   `RelEffCartierDivisor C.f`, `C.X.Modules` and integral
   `arithmeticLambdaLine` have differing domains from complex-fibre
   point divisors `O(p)`, global `q:B→Q` and vertical components.
   Implement **only** necessary scheme-base-change/scalar-extension
   adapters.
2. The Faltings branch **diverges** from main; basic files including
   `DRR/Divisor/Insertion.lean`, `TwistTensor.lean`,
   `DRR/InsertionMaps/FiltrationTwoTerm.lean`,
   `SerreLambda/IntegralTwoTermDeterminantTransport.lean` differ
   from the DRR snapshot. A blind entire-branch merge is unsafe.
3. The DRR source headers explicitly distinguish proof candidates
   from verified modules. No one should mark final insertion/Quillen
   comparisons as done because a source file exists.
4. A module on another Git branch is **not importable** in Lean on
   Faltings until its code and dependent declarations are reconciled.
   Copying only a leaf theorem will fail when dependency files are
   absent or different.
5. The genuine original vertical divisor `X_v` is generally *not*
   the finite-flat horizontal divisor `RelEffCartierDivisor C.f`.
   Thus source vertical stalk/local component work cannot be fully
   replaced by finite-flat horizontal insertion theorems.

## Revised next proof order

**A. Vertical RR:** reuse the five recently checked-at-source
stalk/pullback lemmas; write the **single actual germ-naturality join**,
compile narrowly, then invoke the existing Artinian local quotient,
weighted residue degree and relative RR bridge. Stop adding generic
closed-immersion kernels or numerical pairing definitions.

**B. Faltings metric/determinant:** construct a list of *actually
needed DRR donor imports*, from `OriginalDoubleSupportedBothShortExact`
through S6 exact/finite-model/graded determinant, and review dependency
closure against Faltings. Transfer in small chunks, compile, and only
then write a small original complex-point/base-change adapter, not a
replacement entire determinant theory. Finish the true normalized
E/F insertion comparison with its θ factor and jet residue.

**C. Symmetric-square geometry:** reuse ordered double Cartier ideal
geometry but focus only on *descent* of the original degree-two ideal
through the actual quotient `B→Q` and proof of finite flatness/rank 2.

**D. Nonaffine quotient:** use existing principal equalizer and overlap
data; prove the ONE arbitrary-open invariant structure-sheaf descent,
then categorical scheme factorization. No more isolated norm-localization
theorems without integration.

**E. Main merge discipline:** list overlapping bytes and original
main check receipts first, then use selective file integration / merge
once the target scope compiles. Do not overwrite better checked main
files with Faltings-only drafts.

## Forecast correction

The prior ~140 additional iteration forecast extrapolated the rate at
which independently generated source files accumulate; that is NOT a
valid measure of work after considering the donor's large original
double-insertion and intersection proof infrastructure. Replace the
forecast with **unknown until the exact import/adapter audit and
kernel-verified closure** of A and B. Count only distinct missing
geometric lemmas, conditional consumers discharged and actual Lean
verification, not source files/commits created.


## Independent six-branch reverse-search and deduplicated gap estimate

**Baseline for this additive audit:** Faltings \`077d1956b8fe601ff0ed6502c481ee6f31c92470\`; main \`ebf5dd54181dd79c9b51484058c8e41057255f02\`; DRR \`b08795abfade68d08201b2db09e574855682fc88\`; Mumford \`38fc7f936a696a9a222abcef37d13244eb10b58b\`; Jorgenson \`d9cd5abd8bc95765df127b7de4faa3d888089aac\`; Wentworth \`0555fd026df611c2a30a012ac9dac4df0369fe83\`.

**Import evidence:** The following 12 substantive DRR divisor donor modules all exist on \`codex/drr-branch\` but are absent from the exact Faltings HEAD: \`OriginalDoubleSupportedBothShortExact\`, \`OriginalDoubleSupportedS6Exact\`, \`OriginalDoubleSupportedS6FiniteModel\`, \`OriginalDoubleSupportedS6ModelDeterminant\`, \`OriginalDoubleS6ImageQuotientComparison\`, \`OriginalFiniteStageGradedDeterminant\`, \`OriginalFiniteGeometricGradedDeterminant\`, \`OriginalDoubleIdealMultiplication\`, \`OriginalDoubleKernelExchange\`, \`DoubleTwistNormalizedSwap\`, \`OrderedArithmeticInsertion\`, \`DoubleTwistDeterminantTransport\` (all \`RequestProject/DRR/Divisor/*.lean\`). Their **direct** import lists contain **19 distinct additional project source files** missing on Faltings; a \`Mathlib/\` external dependency was excluded from that count. Some shared imports differ across branches: notably \`DRR/Divisor/TwistTensor.lean\` and \`DRR/PairingMaps/InsertionCoherence.lean\`. This is a lower bound on *transfer dependency work*, not a count of unproved mathematical lemmas.

**Donor verification distinction:** DRR \`b08795ab\` reports a focused successful kernel/ordinary axiom check for \`SerreLambda/SquareZeroIntegralDeterminantScalar\` (generic-fibre map and scalar one in the original determinant basis). The checked result is smaller than the open original E/F versus F/E supported row, graded Koszul and arithmetic two-stage insertion comparison (DRR D2). The original broader DRR double-support/S6 donor files explicitly call themselves uncompiled source candidates. Historical Faltings local Cartier and stalk receipts do not verify the whole branch.

### Remaining *distinct* original-Faltings RR/geometric proof interfaces, after donor deduplication

Count one obligation for each **distinct target-interface/producer family** below; do not count each lemma, dependent reformulation, proof-candidate file or conditional corollary separately. These are gaps, not twelve already-verified claims.

| ID | Distinct remaining core interface | Exact reuse / why it does not eliminate the interface |
|---|---|---|
| A1 | Original surface-to-horizontal vertical-stalk comap/germ equality and its original Artinian quotient | Reuse Faltings checked affine stalk/pullback and main/Faltings Cartier and residue producers; missing \`originalHorizontalVertical_stalkComapCompatibility\` is the true join. |
| A2 | Original vertical-component Euler-characteristic/adjunction increment | Reuse local Cartier lengths; horizontal finite-flat relative RR does **not** equal original vertical-component RR. |
| A3 | Genuine original infinite-place determinant scaling/metric compatibility | Reuse arithmetic determinant-line infrastructure; same-map normalized archimedean comparison remains. |
| A4 | Original arbitrary arithmetic-divisor generation, principal relations, local-rule decomposition | Reuse \`relativeRR_of_horizontalPresentation\` only for the specified horizontal presentation; global divisor decomposition is not supplied. |
| B1 | Original Green diagonal first-jet to cotangent/residue **metric isometry**, smooth atlas and chart independence | Reuse Faltings first-jet source, original Cartier O(p) and Serre geometry; no normalized final isometry found. |
| B2 | Two-order **original** determinant insertion equality, same sheaf carriers, integral lattices, theta defect and Koszul factors | Transfer/adapt the 12 DRR double-support/S6/finite graded donors, and checked square-zero determinant scalar; DRR D2 explicitly leaves final supported-row graded swap and original E/F–F/E equality open. |
| B3 | Canonical normalized Hodge/Bergman area attached to original holomorphic differential pairing | Existing positive auxiliary density and analytic donors do not establish canonical area. |
| B4 | Theta/Abel–Jacobi descent, evaluation/curvature normalization and presentation independence | Existing theta and metric constructions require exact original geometric attachment. |
| C1 | Actual invariant local equation and scheme-theoretic descent of the double Cartier product incidence ideal, including collision | Reuse Faltings ordered rank-two divisor and Mumford affine difference/diagonal sheaf, not merely exact point supports. |
| C2 | Non-zero-divisor/effective Cartier and *descended* incidence map finite **flat rank two**, plus gluing | Existing source gives finite surjective \`Z→Q\` and 1–2 **points** per geometric fibre, not the rank-two module statement. |
| D1 | Global **arbitrary-open** invariant structure-sheaf equalizer, across actual glued quotient atlas | Reuse Faltings fixed principal equalizers, cross-chart naturality, cartesian overlaps, Mumford affine all-open sheaf technology; Mumford's twisted diagonal sheaf is **not** the global \`O_Q ≃ (q_*O_B)^τ\` target. |
| D2 | Genuine arbitrary **nonaffine scheme** target factorization and uniqueness | Reuse Faltings existing global affine-target theorem and \`NonaffineCocone\` consumer; still needs D1 plus local target morphisms and cancellation. |

**Deduplicated core subtotal: 12** distinct interface/producer families (A:4 + B:4 + C:2 + D:2). This is a **planning granularity**, not a theorem count, proof-length estimate, or claim of kernel certification. At finer resolution each line can generate several Lean lemmas. It replaces the former source-file- or iteration-based estimate; the original five high-level parent branches still exist, but their generic reimplementation leaves should no longer be counted as independent gaps.

### Additional theorem endpoints, outside the minimal original RR/geometric core

1. Original volume/effectiveness (Theorem 2): lattice covolume and true Green/theta small-energy geometry.
2. Hodge/height/canonical positivity (Theorems 4–5): component matrix, Néron–Tate theta attachment, global positivity.
3. Noether/elliptic (Theorems 6–7): genuine Mumford section/orders and SAME-map Quillen/delta/genus-one constant. Mumford tip still logs cross-prime norm descent, global section and Quillen/Noether as open; checked local Fin coordinates do not close them.
4. Arithmetic **divisor** zeta (Theorem 8): actual divisor ↔ integral section/unit orbit and Poisson/covolume/uniform bounds.
5. Covering-density (Theorem 9): genuine cover-lift/projection bad-locus and use of Theorem 8 estimates.

Thus **12 core interface families + 5 extra theorem-endpoint programs = 17 distinct *planning buckets*** for the 1984-paper coverage. The separate semistable/degeneration paper adds **one further major program**, not a single lemma, if project scope includes it. Neither 17 nor 18 is a count of the required Lean declarations.

**Other-branch limitations:** \`RequestProject/Mumford/SymmetricSquareIntegralSheaf\` proves an all-open *affine coefficient scheme* sheaf comparison and twisted diagonal data, not arbitrary symmetric global quotient coequalizers. Mumford's current local S6 atlas norm is uncompiled and cross-prime/Deligne/Mumford global layers stay open. Jorgenson's October 13 row/eta proofs support analytic constants, but their live ledger still lacks the original same-frame Quillen metric anchor, compact-family degeneration and global comparison. Wentworth's latest Haar small-mass determinant series is explicitly an uncompiled presentation-level candidate, not the spectral/Faltings-delta bosonization isometry. None removes B1, B3, B4 or endpoint 3 directly.

**Recommendation:** donor-first selective integration for B2, then the small A1 original stalk-germ join; in parallel, focus D1→D2 and C1→C2. Do not equate successful donor source recovery with a finished original-Faltings theorem. Existing ~140-iteration forecast is not supportable from this audit. No Lean/Lake/CI was run as part of this cross-branch inventory.
