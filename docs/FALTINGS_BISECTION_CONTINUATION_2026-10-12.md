# Faltings — continuing bisection ledger (2026-10-12)

Repository: \`ChangweiZhou/arithmetic-cohomology\`. Existing branch: \`codex/faltings-branch\`.
Scope: original 1984 paper, plus independent 2021 degeneration path. No new branch or automatic CI.
**Status convention:** P = checked proof with matching receipt; U = source-only Lean proof candidate; C = conditional consumer; M = missing original mathematical/analytic producer. A theorem written in an uncompiled file **must not** be marked P.

See \`docs/FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md\` for iterations 1–8 and the complete backward trees. This continuation is cumulative: **every iteration lists its own remaining gaps**.

## Iteration 9 — true original scheme-level swap (U)

**Starting branch:** \`576c3f71b108de9d678dbec385ee6b4c193e9d72\`.
**Code commit:** \`e296d3c7227db841e240bc17a40164e9b21db227\`.
**New Lean source:** \`RequestProject/Archimedean/ComplexFibreOriginalOrderedUniversalDoubleSwapDescent.lean\`.

### Bisection

Endpoint: order-independence of the two original point insertions.
- Bisect at geometric map: does the actual \`D=V(I_1 I_2)→B=X_ℂ×X_ℂ\` carry a swap over factor transposition?
- Existing leaf: the original B and T factor swaps exist and are involutions; one tautological-section identity is proved.
- Next leaf: the *second* section identity and invariance of the **actual ideal sheaf product**, not merely of its support.
- Mathematical repair: transport ideal sheaves through an actual scheme isomorphism on every affine chart, identify ideal multiplication under the corresponding ring equivalence; show \`I_1 ↔ I_2\` via the exact original section maps; then invoke the true closed-subscheme map.
- Downstream: obtain \`τ_D:D→D\`, \`j∘τ_D=τ_T∘j\`, \`d∘τ_D=τ_B∘d\`, \`τ_D²=id\`, and both original incidence sections exchanged, all as proposed Lean theorems.

No extra "swap-invariance" hypothesis, synthetic algebra, scalar determinant, or reduced-fibre argument is introduced. The source is **U**; it has not undergone Lean elaboration.

### Remaining gaps after iteration 9

| ID | Remaining first producer / dependency | State |
|---|---|---|
| G-0 | Lean elaboration and kernel verification of iterations 1–9 universal geometry, including flat rank TWO and new swap | U, unchecked |
| G-1 | **Diagonal pullback of the original D swap**: show on the true nonreduced fibre over Δ:X→B that the lifted involution is identity | M; next local leaf |
| G-2 | Construct the actual scheme-theoretic symmetric-square/unordered parameter quotient and descend this finite-flat family with the full equivariant structure | M, after G-1 and verified G-0 |
| G-3 | Transport actual original two-point ideal filtrations to \`H⁰/H¹\`, Čech/S6 complexes, connecting homomorphisms, graded determinant signs, including the collision jet | M |
| G-4 | Glue the actual globally normalized Green \`O(p)\` pointwise Hermitian metric into one positive **smooth sheaf metric**, including arbitrary original affine-chart overlaps | M; separate analytic/geometric leaf |
| G-5 | Identify the supplied area with the genus-normalized canonical Bergman/Arakelov area and original Hodge evaluation | M |
| G-6 | Identify insertion map and **its norm** with actual Green/jet quotient; prove adjacent swap, cancellation, theta/Picard descent and curvature equality | M |
| G-7 | Assemble arithmetic RR from true horizontal, vertical stalk/base-change length, infinite-place torsion norm and principal-divisor generation | M; \`NoetherToRRReverse\` only C |
| G-8 | Prove Theorems 2, 4, 5 via original Haar unit-ball volume, theta-height geometry and genuine component intersections | M |
| G-9 | Prove Theorems 6–7 using global Mumford section, exact node multiplicities, Quillen delta/eta normalization | M; coordinate with \`codex/mumford-branch\`, Jorgenson/Wentworth |
| G-10 | Prove Theorems 8–9 using genuine divisors modulo units, H0 lattice/Green norm, classwise pole and actual covering/lift geometry | M |
| G-11 | For Faltings 2021: true plumbing family, period/Hodge normalization, uniform Green/δ asymptotics, boundary constants | M |

**Priority rule:** G-1 (true diagonal scheme, not its reduced points), then G-2/G-3 for original insertion. Independently G-4/G-5 remain prerequisites for metric. Do not present the 1984/2021 theorems as finished.

**Acceptance:** code file added to existing branch. Static source audit only; no Lean, Lake, CI, \`#print axioms\` or theorem elaboration.


## Iteration 10 — diagonal thickened fibre: scheme swap acts as identity (U)

**Starting branch head:** \`62daa7c447c7bf61ed7290504afded90e9e777c4\`.
**Lean source commit:** \`211878d88307f7d1099286016e66899e171f15c3\`.
**New proof candidate:** \`RequestProject/Archimedean/ComplexFibreOriginalOrderedUniversalDoubleDiagonalSwap.lean\`.

### Backward bisection and repair

1. The previous candidate constructs the original scheme involution \`τ_D:D→D\` over factor swap \`τ_B:B→B\`.
2. Restrict to the *actual scheme-theoretic diagonal* \`Δ:X_ℂ→B\`; the original \`τ_B∘Δ=Δ\` follows from the two real projections.
3. Form the genuine fibre product \`D_Δ := D ×_B X_ℂ\`, so all diagonal nilpotents remain present. The original T-swap is identity on \`D_Δ→T\`: its complex-curve coordinate is fixed and its B coordinate factors through Δ.
4. Since \`D↪T\` is a true closed immersion, it is monic; cancel it to deduce that \`τ_D\` is identity on the actual \`D_Δ→D\` morphism.
5. Construct the induced \`τ_{D_Δ}\` by the genuine pullback universal property and prove \`τ_{D_Δ}=id\` using both pullback projections.

No equality was inferred from the two reduced complex points. This is a source-level *mathematical subclaim*; no Lean check or inference of Sym² representability was performed.

### Remaining gaps after iteration 10

| ID | Remaining first producer / dependency | State |
|---|---|---|
| G-0 | Compile, elaborate and kernel-check all recently drafted universal double sheaf / flatness / swap theorems, with exact imports and axiom audit | U; **unvalidated** |
| **G-1** | Diagonal thickened-fibre invariance \`τ_{D_Δ}=id\` of the original D swap | **U source candidate added in iteration 10; no Lean receipt** |
| **G-2** | Actual quotient \`q:B→Sym²(X_ℂ)\` of the original swap as a scheme, proof of existence and required quotient/base-change/descent properties for \`D\`, including diagonal ramification | **M; first next geometric frontier** |
| G-3 | Construct actual two-stage Čech/S6 cohomology filtration squares, connecting morphisms, H¹ and graded determinant signs on original \`D\`, with first-jet collision | M; not solved by involution |
| G-4 | Glue the normalized Green \`O(p)\) point-fibre norms across arbitrary genuine Cartier charts into a global positive smooth Hermitian sheaf metric | M; original geometric leaf |
| G-5 | Prove the normalized canonical/Bergman area and Hodge evaluation for the genuine complex curve | M |
| G-6 | Prove map-level insertion norm isometry, adjacent-swap/presentation invariance, and actual theta/Picard metrized descent | M |
| G-7 | Finish genuine horizontal/vertical/infinity/principal generators and global arithmetic RR | M |
| G-8 | Original Haar/theta/height and true component-intersection input for Theorems 2,4,5 | M |
| G-9 | Original global Mumford/Noether and elliptic exact delta/eta constants (reuse separate dedicated branches) | M |
| G-10 | Original effective divisors ↔ sections/units, Green weighted H0 class series, positive pole and cover-lift geometry for Theorems 8,9 | M |
| G-11 | Original 2021 semistable analytic family, period plumbing, uniform Green/Quillen delta asymptotics | M |

**Next bisection:** For G-2, distinguish the symmetric-square quotient of the parameter scheme (not yet constructed), descent of the equivariant finite-flat double family, and matching the descended family to the actual universal effective Cartier divisor. In particular, characteristic zero of ℂ permits finite-group invariant theory locally, but proof of local invariant rings and gluing to a scheme quotient cannot be replaced by a scalar symmetric expression. Existing \`D\` swap and its diagonal identity provide only the covariance prerequisites.

**Acceptance:** New Lean file committed to the existing \`codex/faltings-branch\`; neither this file nor the preceding swap-descent proof was compiled. All new source remains U.


## Iteration 11 — cartesian original relative swap (U)

**Starting branch head:** \`d48794a730a6937bd94d2625d0e0f6238f15cd18\`.
**Lean source commit:** \`401f8458605cd3c823ac73d882f0f5239ecdd038\`.
**New proof candidate:** \`RequestProject/Archimedean/ComplexFibreOriginalOrderedUniversalDoubleSwapCartesian.lean\`.

### Backward bisection and repair

The preceding rounds supplied (as source U) an actual \`τ_D:D→D\` over \`τ_B:B→B\`, with \`τ_D²=id\`, and its scheme-theoretic diagonal restriction. The next obstruction for descending the real original finite family is a **cartesian transport square**, not mere equality of its two pointwise fibres.

1. Upgrade the original D-swap to \`IsIso τ_D\` using its *proved involution*, similarly \`IsIso τ_B\`. These are TRUE original morphisms, not a family of abstract vector-space linear equivalences.
2. Use the independently pinned \`IsPullback.of_horiz_isIso\` with the original \`τ_D≫d=d≫τ_B\` to produce the cartesian square \`(τ_D,d,d,τ_B)\`.
3. Obtain the canonical scheme isomorphism \`D ≅ D×_{B,τ_B}B\`, verify BOTH true projections equal \`τ_D\` and \`d\` respectively. This captures the original nonreduced collision via genuine scheme base change.

These are useful *equivariant descent input data* but do **not** construct \`Sym² X_ℂ\` or prove descent effective. All statuses remain source-only U.

### Remaining gaps after iteration 11

| ID | Remaining first producer / dependency | State |
|---|---|---|
| G-0 | Elaborate/kernel-check newly drafted universal double, finite-flat, swap, diagonal and cartesian transport (including pinned API correctness and axiom inspection) | U; **unvalidated** |
| G-1 | Diagonal scheme-theoretic swap fixed on actual nonreduced \`D_Δ\` | U source candidate, iteration 10 |
| G-2a | Cartier original equivariant transport \`D ≅ D×_{B,τ_B}B\`, both projections and involutive 1-cocycle | **U source candidate, iteration 11**; true descent still open |
| **G-2b** | **Construct original scheme \`Sym²(X_ℂ)\`** with actual geometric quotient morphism \`q:B→Sym²(X_ℂ)\` and affine-local invariant ring identifications on true original curve charts, including ramified diagonal | **M; next first missing geometric producer** |
| G-2c | Descend original actual finite-flat double family, both Cartier divisor ideal and incidence quotient along \`q\`; verify local ↔ global gluing | M, follows quotient geometry + equivariance |
| G-3 | Original coherent 2-point \`H⁰/H¹\` determinant filtration, exact connecting maps and Koszul/graded signs incl first jets | M |
| G-4 | Global smooth positive original Green \`O(p)\` sheaf-metric atlas, especially distinct-chart pole gluing | M |
| G-5 | Original genus-normalized Bergman/Arakelov area, Hodge identification | M |
| G-6 | Original Green/jet determinant isometry, adjacent-swap and full theta/Picard curvature descent | M |
| G-7 | True horizontal/vertical/infinite/principal arithmetic RR attachment | M |
| G-8 | Original paper Theorems 2/4/5: Haar, theta-height, surface component geometry | M |
| G-9 | Original Noether/Mumford, elliptic delta/eta global normalizations (distinct branches) | M |
| G-10 | Actual global arithmetic-divisor/section/unit lattice and class pole; covering lift/projection for T8/T9 | M |
| G-11 | Original 2021 semistable/plumbing family and moving-surface Green/delta estimates | M |

**Next iteration leaf for G-2b:** identify a real original affine curve coordinate neighborhood stable under factor swap, construct the affine invariant subalgebra of \`Γ(U×U,O)\`, prove its symmetric-coordinate presentation, produce the true \`Spec\` quotient charts and restriction gluing, and only then obtain the original \`q:B→Sym²(X)\`. Local symmetric-polynomial algebra without original scheme charts and gluing is insufficient.

**Acceptance:** third new code module committed to original branch; pinned categorical lemma inspected as source, but no Lean/Lake/CI/axiom check. No original Faltings theorem reclassified as proved.


## Leaf-node register after iteration 11 — exact first absent producers

This subregister refines the M entries above, without reclassifying already source-drafted sheaf identities as original-paper conclusions. The identifier at right names the smallest demonstrable mathematical bridge, not a compiler error. An **M** entry is not discharged by the existence of a conditional numerical theorem.

| Leaf | Exact missing original producer | Available upstream code / reuse |
|---|---|---|
| **S1** | Construct the actual algebraic quotient \`B→Sym² X_ℂ\` with diagonal quotient chart and complete opens/affine restrictions | \`Mumford.SymmetricSquareChart.invariantEquiv\` identifies **abstract affine-line polynomial** invariants; \`...DoubleSwapCartesian\` supplies true original equivariant geometry (U). The required original-curve quotient is not given |
| **S2** | Prove gluing for invariant algebras across original overlap and mixed-chart swap orbits \`U×V ↔ V×U\` | \`...OriginalLengthTwoCoordinateCocycle\` has true local derivative transition formulas, but no invariant structure-sheaf gluing |
| **S3** | Descend the actual \`D⊂T\` Cartier ideal and finite-flat map from B to Sym²X, with full scheme-theoretic collision data | \`...UniversalFiniteFlatDegreeTwo\`, \`...DoubleSwapDescent\`, \`...DoubleDiagonalSwap\` and \`...DoubleSwapCartesian\` remain U |
| **S4** | Identify descended family with *universal effective Cartier degree-two divisor*, not only a family of length-two fibres | Original relative double ideal and local \`...DoublePointSymmetricSpecialization\` are upstream U |
| **I1** | Build genuine two-order insertion filtration **squares of sheaf exact sequences** on the actual original relative curve, including collision | \`...UniversalInclusionCoherenceClosed\` / \`...UniversalSupportedIncidenceExact\` are U; conditional \`DRR.InsertionMaps.FiltrationTwoTerm\` doesn't construct the square |
| **I2** | Apply true derived \`Rπ_*\` / the original Čech/S6 finite two-term model to both insertion squares; retain \`H¹\`, boundary homomorphisms and torsion | Reuse current S6 models; do not suppress higher cohomology |
| **I3** | Identify graded determinant isomorphisms, Koszul signs and actual relative quotient line on both orders; prove base-change for genuine arithmetic horizontal divisors | \`DRR.Divisor.arithmeticInsertion\` and generic determinant-filtration identities are conditional upstream |
| **M1** | Produce globally compatible smooth positive original O(p) Hermitian sheaf metric from pole/off-pole norms, proving distinct-neighborhood overlaps | \`ComplexFibreOriginalGreenDualSmoothEquationOverlap\`, \`...GreenPoleOffPoleAgreement\`, and \`...GreenDualPointwiseMetric\` are pointwise/local source ingredients |
| **M2** | Identify \`ω\` H0 evaluation with actual relative differential cotangent frames; genus positivity and \`(i/2)\int ω∧\bar η\`, yielding canonical Bergman area | \`Theorem1CanonicalBergmanEvaluation\` is narrower U; arbitrary prescribed smooth \`A\` is not canonical |
| **M3** | Prove original quotient determinant norm is precisely Green/jet residue metric through collision | \`Theorem1OriginalGreenJetResidue\`, \`...GreenFrameInsertion\`, local source; canonical arithmetic map is not identified |
| **M4** | Prove adjacent swap, cancellation and general divisor-presentation independence; then global theta/Picard curvature and isometric descent | Reciprocity and scalar recurrence do not imply map-level line isometry |
| **R1** | Original horizontal finite-flat arithmetic divisor insertion, Haar/covolume torsion comparison and residual adjunction | Existing arithmetic insertion and S6 machinery are reusable, not assembled on original Faltings metric |
| **R2** | Prove \`originalHorizontalVertical_kernelBaseChangeCondition\` for true vertical surface-ideal stalk and true horizontal fibre kernel, both inclusion directions | \`ForwardVerticalTensorKernel\`, \`ForwardVerticalIdealSheafBaseChange\`, \`ForwardVerticalStalkQuotientComparison\` are upstream candidates; missing reverse local identification |
| **R3** | True component multiplicity, finite-field curve RR, component adjunction, intersection-weighted length sums | \`ForwardResidueFieldDegree\` and transverse Cartier calculations are narrower existing inputs |
| **R4** | Original infinity norm/Euler scaling with Faltings's infinite intersection convention; generation of all original Arakelov divisors modulo principal relations | \`NoetherToRRReverse\` remains a conditional consumer |
| **V1** | Original Theorem 2 L2 unit-ball Haar volume and two-scale Green/theta smoothing, then small-energy asymptotic | \`Section3VolumeReverse\` is a conditional epsilon-estimate consumer |
| **H1** | True arithmetic vertical fibre intersection form/radical and original theta–Néron–Tate metric relation; effectiveness and canonical self-intersection positivity | Graph linear algebra / \`RRToHodgeReverse\` are not original surface geometry |
| **N1** | ONE global canonical Mumford section, its finite-place orders on SAME section and integral descent | Independent \`codex/mumford-branch\`, original node-local cotangent computations reusable |
| **N2** | Actual Quillen/delta/eta normalization and elliptic discriminant divisor/metric on Faltings's original genus-one family | Coordinate with separate Jorgenson/Wentworth and DRR, not a scalar formula alone |
| **Z1** | Genuine original effective Cartier divisors modulo original unit group ↔ nonzero H0 lattice sections (including excluded components), class-by-class | \`DivisorZetaGeometricH0UnitOrbit\` supplies H0/unit action only |
| **Z2** | Original archimedean H0 Green-weighted norm and covariance, non-diagonal lattice theta–Poisson/covolume and fixed-class positive pole with exact residue | Reuse \`DivisorZetaActualUnitEpstein\`, \`...LatticeMellin\`; rank-one ideal-class zeta is not sufficient |
| **Z3** | True global arithmetic class-decomposition and uniform coercive Gaussian class bound; negligible reducible divisors | \`DivisorZetaGlobalPoleFromPacking\` is C, needs inputs |
| **Z4** | Original cover image locus, height/projection formula, divisor lifts, bad-locus dimension saving and all residue degrees | \`DivisorZetaBadImageDensity\`, \`...CoverPushforward\` are conditional |
| **D1** | Original 2021 semistable plumbing curve family with normalized analytic coordinates, edge-length/period matrix relation | Finite graph Poisson/spectral identities do not construct moving complex geometry |
| **D2** | Uniform actual Green \`G_t\` asymptotics across annuli, separating/nonseparating nodes and moving diagonals, bounded error | Original graph/tent identities alone are finite models |
| **D3** | Quillen/δ determinant plumbing with correct \`−6 log det Im Ω\` contribution, including constants and model-change functoriality | Must not drop period-determinant term in one-loop cases |

### Static source acceptance check

The three new source candidates contain **25 named declarations** (11+9+5); all their direct \`RequestProject.*\` imports exist at the inspected branch head, and no literal top-level \`sorry\`, \`admit\`, or \`axiom\` appears in those three files. Pinned Mathlib definitions for \`Scheme.IdealSheafData.map\`, \`subschemeMap\`, isomorphism/ideal transport and \`IsPullback.of_horiz_isIso\` were inspected. This is **not** proof elaboration, a global import graph/build check, a successful axiom audit, or a certification that all 25 statements are correct Lean proofs. Do not overread it.


## Iteration 12 — affine invariant quadratic integrality, not global Sym² (U)

**Starting branch head:** \`e6ece2f01accdb34ad10f8dfa4a263473cc4a469\`.
**Code commits:** \`43db78572c0f93ebb5242babc0fd1b8d326b9955\`, API correction \`41baa266696285767acdcb97556fd50876d513bf\`.
**New Lean source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricInvariantQuadratic.lean\`.

### Backward bisection

**Target S1:** A true affine invariant quotient over an original scheme-theoretic pair chart.
First leaf is intrinsic: for an arbitrary original *invariant affine* coordinate algebra \`A\` and an involutive \`k\`-algebra automorphism \`τ\`, construct the **actual fixed subalgebra** \`S=A^τ\`, the trace/norm elements \`t_x=x+τx\`, \`n_x=xτx\`, and prove that each \`x\` obeys \`x²-t_x x+n_x=0\` with \`t_x,n_x∈S\`. The new source constructs precisely these data, an explicit monic quadratic polynomial and an actual \`Spec A→Spec S\` morphism. Pinned Mathlib's \`IsIntegralHom.SpecMap_iff\` plus \`algebraMap_isIntegral_iff\` supply the genuine scheme-integrality bridge. In particular, this is **not** an unjustified claim that the arbitrary original curve chart is a polynomial ring, or that finite group invariants automatically give a rank-two free module.

### Remaining gaps after iteration 12

| ID | Precise unresolved obligation | State |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom receipts for iteration 12 and all prior source-only geometry | U; **unvalidated** |
| G-1 | Actual D involution, diagonal fixedness, cartesian equivariance from iterations 9–11 | U; no kernel receipt |
| S1a | Fixed-subalgebra quadratic equation and \`Spec A→Spec(A^τ)\` integral morphism for ANY supplied genuine invariant affine algebra | **U source candidate added**, iteration 12 |
| **S1b** | Produce actual \`τ_B\`-stable affine opens on \`B=X×X\`, construct their TRUE \`Γ(B,U)\` involution, and instantiate S1a | **M; next first leaf** |
| S1c | Prove those true invariant affine opens cover B near all original pairs, including off-diagonal; retain arbitrary genus | M |
| S1d | Identify original invariant rings on all such opens with true local quotients; prove affine coordinate overlap descent and finite-type/finite quotient | M |
| S2 | Glue \`Spec Γ(B,U)^{τ_B}\` to a global scheme representing \`Sym² X\`, and build actual \`B→Sym² X\` | M |
| S3–S4 | Descend true original finite-flat D and its Cartier ideal and prove universality as relative effective divisor | M |
| I1–I3 | Actual sheaf filtration squares, Čech/S6 derived H0/H1 and determinant signs, base change and quotient norms | M |
| M1–M4 | Original smooth Green metric, canonical Bergman area, metric insertion and theta/Picard descent | M |
| R1–R4 | Horizontal, vertical, infinity and principal generators required for original arithmetic RR | M |
| V1,H1 | Theorem 2 Haar smoothing, original surface intersection and theta–height, Theorems 4–5 | M |
| N1–N2 | Original global Noether/Mumford section and elliptic/discriminant/Quillen normalization | M; coordinate with separate branches |
| Z1–Z4 | Original effective divisor ↔ H0/unit geometry, Green-weighted lattice, pole, covering image/lift | M |
| D1–D3 | Faltings 2021 semistable family and uniform Green/period/δ degeneration | M |

**Important obstruction:** Taking invariants of \`Γ(B,O_B)\` alone does NOT construct \`Sym²(X)\`; for connected projective \`X/ℂ\`, these global functions may be only constants. True swap-STABLE affine chart neighborhoods, their quotient maps and their gluing are indispensable. Reuse \`RequestProject/Mumford/SymmetricSquareChart\`, \`...AffineCover\`, \`...IntegralSheaf\`, and \`...IntegralTransitions\` for the verified **polynomial affine-line model**, but do not silently identify them with real genus-g curve charts.

**Acceptance:** Lean source and API correction committed to existing branch; no compilation, CI, axiom reports or mathematical completion claim. First original-curve geometric leaf S1b remains open.


## Iteration 13 — genuine original affine-open Cartesian square and order-swap (U)

**Starting branch head:** \`c0b5d89aeb9df849568241f61d8e6fbc394091f2\`.
**Lean source commit:** \`cf80a7d8dea9c9ee107a8862c00cdada211ee64a\`.
**Source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricChartGeometry.lean\`.

### Backward bisection

Original quotient construction demands chartwise Zariski geometry, not merely polynomial invariants. Given an ACTUAL affine open \`U\` of the original complex curve \`X\`, the new source constructs:
- \`U.toScheme→X→Spec ℂ\` as genuine original scheme morphisms;
- \`B_U:=U×_{Spec ℂ}U\`, with its actual maps to \`B=X×X\`;
- the genuine factor-exchange map \`τ_U:B_U→B_U\`, proves \`τ_U²=id\`;
- a scheme-level equality \`τ_U≫j_U=j_U≫τ_B\`, proved by the two true projection equations.

This is a needed specialization of the earlier global B involution, without identifying an arbitrary original curve affine open with \`Spec ℂ[x]\`. Neither affine coordinate ring action nor invariant quotient chart has yet been attached.

### Remaining gaps after iteration 13

| ID | Precise next mathematical producer | Status |
|---|---|---|
| G-0 | Lean/kernel confirmation of all iteration 9–13 candidates | U; unchecked |
| S1a | Involutive fixed-subalgebra and monic quadratic integrality / affine Spec map | U, iteration 12 |
| **S1b(i)** | Actual \`B_U=U×U\`, chart map \`j_U:B_U→B\`, genuine \`τ_U\`, equivariance square | **U source added, iteration 13** |
| **S1b(ii)** | **Prove B_U affine, construct its actual global ring involution from \`τ_U.appTop\`, verify algebra-over-ℂ and \`τ^2=id\`** | **M; first next leaf** |
| S1b(iii) | Apply fixed-ring integrality to \`Γ(B_U,O)\`; make true \`Spec Γ(B_U)→Spec Γ(B_U)^{τ}\` quotient candidate and prove comparison with B_U via its affine isomorphism | M |
| S1c | Show suitable original \`U×U\` chart neighborhoods jointly cover ALL \`B=X×X\`, including off-diagonal pairs; may require nontrivial curve point-avoidance/ample-divisor argument | M |
| S1d,S2 | True quotient overlap restrictions, finite type, invariant-ring gluing, global \`Sym² X\` and geometric quotient | M |
| S3–S4 | Descend actual original finite-flat D and Cartier ideal and prove universal effective degree-two divisor | M |
| I1–I3 | Exact original insertion squares and Čech/S6/H0-H1 determinant/norm comparison | M |
| M1–M4 | Smooth original Green O(p) sheaf metric, canonical Bergman area, map-level norm isometry and theta/Picard descent | M |
| R1–R4 | Horizontal/vertical/infinite/principal original arithmetic RR generation and equality | M |
| V1,H1 | Original volume/effectivity, true height/intersection comparisons | M |
| N1–N2 | Global Noether/Mumford and elliptic/Quillen normalization (separate branch interfaces) | M |
| Z1–Z4 | Original divisor/unit/H0 lattice, fixed-class pole and covering geometry | M |
| D1–D3 | True semistable analytic/plumbing family, period and Green/δ asymptotics for 2021 paper | M |

**Acceptance:** committed to \`codex/faltings-branch\` only. No Lean/Lake/CI/kernel. This iteration constructs scheme-level chart geometry, not yet a representative invariant affine quotient or a global symmetric square.


## Iteration 14 — original U×U affine, scalar swap, and integral quotient chart (U)

**Starting branch head:** \`94ef02c2fe239121515c48c8e880438a763aade2\`.
**Source commits:** \`ed71fd2d3fe065e453ab3d49afd4f4819fb2a2bf\` and narrower proof edit \`06a06fe333a92d9863a02c60c257a84fa74938d6\`.
**New Lean module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricChartAffineInvariants.lean\`.

### Bisection and source-level amendment

This connects the preceding real original \`B_U=U×_ℂ U\` chart to the **actual affine coordinate ring**, rather than quietly treating \`Γ(U×U,O)\` as a polynomial ring. Pinned Mathlib has an affine-fibre-product instance; the original \`U\` is already an affine open. The source derives \`IsAffine B_U\`. The original scheme swap \`τ_U\` yields a true automorphism of \`A_U=Γ(B_U,⊤)\` via \`τ_U.appTop\`, with involutivity inherited from \`τ_U²=id\`. The actual structure map \`B_U→Spec ℂ\` provides \`affineSectionAlgebra\`; preservation of that structure morphism derives ℂ-linear \`AlgEquiv\`. Applying the iteration-12 fixed-subalgebra result yields a TRUE Spec-ring integral quotient candidate
\[
\operatorname{Spec}(A_U)\longrightarrow\operatorname{Spec}(A_U^{\tau_U}).
\]
The construction still needs \`B_U≅Spec A_U\` wired into the quotient square, finite-type/finite-map proofs, actual parameter-cover existence and gluing. The module is **U**, not kernel checked.

### Remaining gaps after iteration 14

| ID | Exact remaining original mathematical producer | State |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom audit of iteration 9–14 source chain (especially original line gluing and affine-ring involution) | U; unchecked |
| S1a | Generic involutive fixed-ring quadratic integrality and scheme Spec map | U, iteration 12 |
| S1b(i) | Original chart \`U×_ℂU→X×_ℂX\` and scheme swap equivariance | U, iteration 13 |
| **S1b(ii)** | Actual \`IsAffine B_U\`, \`Γ(B_U,O)\` ring involution preserving ℂ and integral invariant Spec morphism | **U source candidate, iteration 14** |
| **S1c(diagonal)** | Make the ORIGINAL diagonal map \`Δ:X→X×X\` factor through these genuine U×U charts and prove local swap fixedness | **M; next small leaf** |
| **S1c(off-diagonal)** | Show these original U×U affine chart images cover ALL pairs (p,q) (common-affine-neighborhood/ample divisor avoidance), or supply an independent orbit-stable affine cover | M, nontrivial geometry |
| S1d | Compare actual \`B_U≅Spec Γ(B_U,O)\` with local invariant quotient morphism and show \`Spec(A_U)→Spec(A_U^τ)\` is finite, with correct diagonal ramification | M |
| S2 | Original invariant-ring restriction on overlaps and mixed charts; scheme gluing to true global Sym² | M |
| S3–S4 | Descend original D finite-flat/Cartier and prove degree-two universal effective divisor | M |
| I1–I3 | True original 2-stage exact-sheaf/derived Čech H⁰,H¹/determinant-norm comparison | M |
| M1–M4 | Global smooth original Green O(p), Bergman/ω, insertion metric, theta/Abel–Jacobi descent | M |
| R1–R4 | Original horizontal, vertical, infinite and principal Arakelov RR increments and generation | M |
| V1,H1 | Faltings Theorems 2/4/5 original Haar, height, intersection, positivity inputs | M |
| N1–N2 | Global Mumford/Noether section and elliptic/Quillen constants via other branches | M |
| Z1–Z4 | Actual effective divisor/unit quotient, Green H0 lattice class poles, cover bad images/lifts | M |
| D1–D3 | Original semistable 2021 plumbing/period/Green/δ asymptotics | M |

**Critical caution:** Integrality of the affine fixed-ring extension is not yet finiteness, finite flatness, or geometric quotient representability. The original universal finite-flat \`D→B\` and the prospective quotient \`B→Sym² X\` are distinct morphisms. The identity \`τ_D=id\` on the nonreduced diagonal is necessary equivariant data, but not effective descent alone.

**Acceptance:** two source commits on existing branch. No new branch, compiler, CI, or axiom inspection.


## Iteration 15 — original diagonal factorization through true U×U (U)

**Starting branch head:** \`936907ef65ee9f89b2d6f2e0be7a5f1300f40721\`.
**Source commit:** \`f0bada7bace5e6cffe195dd60d0f5ce61496e023\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricChartDiagonal.lean\`.

### Backward bisection and source amendment

The predecessor left original diagonal coverage unresolved. For EACH actual affine open \`U⊆X_ℂ\`, the new source constructs its literal scheme diagonal \`Δ_U:U→B_U=U×_ℂU\`, proves the two identity projection equations and the original square \`Δ_U≫j_U = i_U≫Δ_X\`. It also proves \`Δ_U≫τ_U=Δ_U\` by true pullback hom-ext, not pointwise arguments. The standard affine-open cover of X can then be reused to place the original diagonal in these chart diagrams. A separate global cover theorem on the scheme B has NOT been constructed and is not claimed.

### Remaining gaps after iteration 15

| ID | First remaining original producer | Status |
|---|---|---|
| G-0 | Elaborate/kernel-check all new original curve chart/invariant code and preexisting universal double-source chain; inspect axioms | U; NO check |
| S1a | Invariant quadratic equation and integral Spec morphism, in an actual supplied affine ring | U, iteration 12 |
| S1b(i–ii) | Original U×U chart, scheme transposition, true affine coordinate action, integral invariant quotient candidate | U, iterations 13–14 |
| **S1c(diagonal)** | True \`Δ_U\` factorization over \`Δ_X\` and swap-fixedness as scheme morphisms, for arbitrary original affine U | **U source candidate, iteration 15** |
| **S1c(off-diagonal)** | **Choose an affine U containing BOTH arbitrary original original curve points p,q, or produce a different stable-affine orbit cover; prove images jointly cover B** | **M — next essential geometric leaf** |
| **S1d** | Actual \`B_U≅Spec Γ(B_U,O)\`, original invariant quotient finiteness and diagonal ramification comparison with local normalized first-jet quadratic algebra | M |
| **S2** | Glue quotient charts and invariant structure sheaves across original restrictions and mixed charts to genuine Sym² X and q:B→Sym² X | M |
| S3,S4 | Effective descent of original D finite-flat relative degree-two Cartier family with canonical universal property | M |
| I1,I2,I3 | True two-order original sheaf/derived exact insertion squares, H0/H1 connecting maps, Koszul signs and arithmetic base change | M |
| M1,M2,M3,M4 | Original global smooth Green O(p) metric, canonical area, Green/jet determinant metric isometry, theta/Picard descent | M |
| R1,R2,R3,R4 | Original horizontal, vertical, infinite and principal-divisor arithmetic RR proof | M |
| V1,H1 | Haar smoothing, original Hodge/theta-height/surface positivity for Theorems 2/4/5 | M |
| N1,N2 | Original global Mumford/Noether and normalized elliptic/Quillen terms, owned by separate branches | M |
| Z1,Z2,Z3,Z4 | Original effective divisor/unit-H0 identification and fixed-class pole, uniform Gaussian estimates, cover geometry | M |
| D1,D2,D3 | 2021 semistable plumbing family, actual moving Green asymptotics and delta/period normalization | M |

**Further bisection for S1c(off-diagonal):** Original smooth projective geometrically integral complex curve admits a common affine open for a finite set of closed points under appropriate projectivity assumptions, e.g. complement of a positive effective Cartier divisor avoiding those points. Formal proof requires the original projective ample-section point-avoidance lemma (possibly after a power), the open being affine, and actual induced cover of all B-points, including non-closed scheme points. Do not assume two disjoint nonempty Zariski opens on an irreducible curve: such opens generally intersect. The alternative is a genuinely affine invariant chart orbit construction, with mixed pairs explicitly included. No theorem is claimed without that original geometry.

**Acceptance:** iteration 15 code committed, no compiler, CI, new branch, Parshin edits, or axiom certificates.


## Iteration 16 — finite invariant quotient for original affine U×U (U)

**Starting branch HEAD:** \`7f3ac38c6115e4ea6eb9d3aaa6bb1cd728abaed1\`.
**Source commit:** \`4b903a5e95bb1819e3c4fc120799b7dcac4a5b70\`.
**Lean source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricChartFiniteQuotient.lean\`.

### Backward bisection and amendment

The iteration-14 invariant chart map was only known as an **integral** morphism at source. A global symmetric-square quotient requires genuine *finite* coordinate maps. This iteration separates finite type from integrality and composes them:

1. **Original geometry:** For a real affine open \`U\` of the original smooth complex fibre, its genuine square \`B_U=U×_ℂU\` is affine. Original smoothness gives local finite type of the curve, hence of the pulled-back chart and its structure morphism \`B_U→Spec ℂ\`. The existing \`affineSection_finitePresentation\` producer then yields finite type of the actual coordinate ring \`A_U=Γ(B_U,O)\` over ℂ.
2. **Actual invariant algebra:** For its true algebra involution \`τ_U\`, define \`S_U=A_U^{τ_U}\` and reuse the EXPLICIT quadratic integrality equation from iteration 12. Since ℂ maps into \`S_U\`, finite type of \`A_U\` over ℂ implies finite type over \`S_U\` by the pinned restriction-of-scalars theorem.
3. **Ring/scheme finiteness:** Pinned Mathlib \`Algebra.IsIntegral.finite\` derives \`Module.Finite S_U A_U\`; \`IsFinite.SpecMap_iff\` then gives a genuine **finite Spec-map** on the true original U×U chart.

This is a source-level finite quotient *candidate*. It is NOT a free rank-two quotient (generally false for arbitrary involutive affine rings), does NOT prove the necessary cover of all original pair points, and does NOT glue the quotient to \`Sym²X\`. It is NOT interchangeable with the finite-flat universal double \`D→B\`.

### Remaining gaps after iteration 16

| ID | First remaining producer | Status |
|---|---|---|
| G-0 | Pinned Lean elaboration, standard-axiom receipts and mathlib API checks for all iterations 9–16 | U; unvalidated |
| **S1a** | Monic quadratic integrality of actual chart invariants | U source, iteration 12 |
| **S1b** | Original affine \`U×_ℂU\`, scheme swap, coordinate algebra action and chart map | U source, iterations 13–14 |
| **S1c-diagonal** | Original diagonal factorization \`Δ_U≫j_U=i_U≫Δ_X\`, and literal involution-fixedness | U source, iteration 15 |
| **S1d-finite** | Finite-type original \`A_U/ℂ\` and \`Module.Finite(A_U^{τ_U},A_U)\`, finite Spec quotient | **U source, iteration 16** |
| **S1c-offdiagonal** | Prove every original ordered pair lies in a swap-stable affine chart, e.g. common affine neighborhood from genuine original projective geometry | **M — next geometric bottleneck** |
| S1d-geometry | Identify \`B_U≅Spec A_U\`, prove actual quotient-local diagram and characteristic-zero diagonal ramification/quotient universality | M |
| S2 | Prove true original invariant-ring restrictions, mixed-chart overlap gluing and global representable \`Sym²X\` | M |
| S3,S4 | Effective finite-flat Cartier double-divisor descent to Sym² and universal degree-two property | M |
| I1,I2,I3 | Original cohomological insertion squares, true H⁰/H¹/Čech connecting maps, determinants/signs and Green norm | M |
| M1,M2,M3,M4 | Smooth original O(p) Green metric, canonical Bergman area and theta/Abel–Jacobi/isometry comparisons | M |
| R1,R2,R3,R4 | Original arithmetic RR horizontal, vertical, infinite, principal generation and normalization | M |
| V1,H1 | True original section volume, Hodge index and height positivity | M |
| N1,N2 | Same-section global Mumford, Noether, elliptic Quillen/eta/delta | M; owned by dedicated branches |
| Z1,Z2,Z3,Z4 | Actual effective divisor H0/unit identification, weighted arithmetic zeta pole, reducibles, cover lift | M |
| D1,D2,D3 | Genuine Faltings 2021 semistable family and Green/period/δ asymptotics | M |

**Most urgent S1c-offdiagonal leaf:** produce the required original curve common-affine-neighborhood/finite-section avoidance theorem, or replace the diagonal-chart strategy by an explicit original involution-stable affine orbit cover. Even after a covering is built, S1d-geometry and S2 remain genuinely separate.

**Acceptance:** code commit to original Faltings branch, source-only, NO Lean compilation/CI/axiom checks and no false statement that global \`Sym²X\` or Faltings RR has been completed.


## Iteration 17 — original two-point common affine via existing homogeneous Proj avoidance (U)

**Starting branch HEAD:** \`66f669cdce26a0398ad443b6b9f7957a724cccdc\`.
**Source commits:** \`04028673139c2fd64f9eabf870bbed2e2318d991\`, binder correction \`45eedb20b19e6d786a89c64656ade84047fed6b9\`.
**New original-geometry module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricCommonAffine.lean\`.

### Bisection result and exact source amendment

The S1c "common affine open containing both arbitrary original curve points" gap is **source-closed U**, without a new embedding theorem. Key discovery: the existing \`RequestProject.SerreLambda.HomogeneousAvoidance.finite_subset_Proj_basicAffine\` (the reusable *finite homogeneous prime avoidance* result) already produces a homogeneous basic affine open of an ACTUAL projective spectrum containing any finite set of scheme points — including non-closed points.

The *actual original* complex fibre \`complexFibre C σ\` maps AFFINELY into the ORIGINAL ARITHMETIC projective spectrum, via

\[
 X_{\mathbf C}\xrightarrow{\ \mathrm{complexFibreι}\ } C.X
    \xrightarrow{\ C.embedding\ } \mathbb{P}^{C.dimension}_{\mathcal O_K}.
\]

The base map \`Spec ℂ→Spec(𝓞 K)\` is affine (map between affine schemes); the first arrow is its **actual base change**, hence affine; the second arrow is a **closed immersion**, hence affine. No false assertion that \`X_C→C.X\` is itself a closed immersion or that a complex-projective-space base-change iso has been proved.

New source declarations:
- \`commonAffineOfAffineMapToProj\`: given a real affine morphism \`Y→Proj 𝒜\` and any two scheme points of Y, pull back the EXISTING projective homogeneous common affine open;
- \`complexFibreOriginalToArithmetic_isAffineHom\`: derive affineness from actual original base-change square;
- \`complexFibreOriginalToArithmeticProjective_isAffineHom\`: compose with the true original closed projective embedding;
- \`complexFibreOriginalTwoPoints_commonAffine\`: actual any-two-point common affine neighborhood of the original complex fibre;
- \`complexFibreOriginalOrderedPair_commonAffineProjections\`: apply it to BOTH genuine projections of EVERY scheme point of B=X_C×X_C.

No \`SmoothOfRelativeDimension\`, algebraic closedness of ℂ, or closed-point condition is needed for the **common-affine-neighborhood lemma itself**. It is an original scheme-geometric producer, not an artificial polynomial chart. This is a new useful source candidate, **not an elaborated Lean proof**.

### Remaining gaps after iteration 17

| ID | Actual first missing mathematical producer | Status |
|---|---|---|
| G-0 | Lean elaboration, proof kernel + axiom audits for iterations 9–17 and inherited universal finite-flat/determinant sources | U, not run |
| **S1c common affine** | Original any-two-point common affine opens, including arbitrary non-closed points, and actual B projections | **U source-closed in iteration 17** |
| **S1c chart-cover edge** | Prove that the actual \`j_U:(U×_ℂU)→B\` is an open immersion **and** has underlying image exactly the pairs whose two original projections belong to U; conclude the j_U images cover *all* B | **M — next first leaf** |
| S1d affine quotient normalization | Identify actual \`B_U≅Spec Γ(B_U,⊤)\` and resulting genuine scheme quotient map, with correct original chart structure | M |
| S1d stabilizers/ramification | Compare the true fixed-ring quotient and the local original jet/quadratic diagonal; prove diagonal ramification instead of inferring from set-theoretic two-point support | M |
| S2 chart-overlap glue | Prove overlap maps of true invariant rings, produce the global separated scheme \`Sym² X\` and real quotient \`B→Sym² X\` | M |
| S3–S4 descent | Descend genuine finite-flat degree-two original universal double \`D→B\`, line/Cartier ideal and universal property to Sym² | M |
| I1–I3 insertion | Original two-order sheaf/Cech/S6 two-term exact filtration squares; H¹, connecting maps, graded signs; actual insertion norm/base-change | M |
| M1–M4 metric | Original global smooth Hermitian O(p) Green atlas, canonical Bergman area and genus, Green/jet isometry, theta/Picard descent | M |
| R1–R4 RR | Horizontal/vertical/infinite/principal arithmetic RR genuine geometry, residue/adjunction/volume | M |
| V1,H1 | Original Haar-volume/effectiveness, Néron–Tate/theta, component intersections, Hodge index/positivity | M |
| N1–N2 | Original global Mumford/Noether section and normalized elliptic/Quillen terms, reuse dedicated branches | M |
| Z1–Z4 | Original divisor↔section/unit, class Green L² lattice zeta, positive pole, actual covers and projection formula | M |
| D1–D3 | Original 2021 moving semistable analytic family and period/Green/δ asymptotics | M |

**Next iteration 18:** prove the original scheme-level \`U×U→X×X\` open immersion via base change/composition of true \`U→X\` immersions, then the *exact open image formula*. Use the source-closed projection common-affine theorem to deduce \`⨆_U image(j_U)=⊤\`; do not mistake pairwise projection membership for the already-proved existence of a chart-lift point. Work only in the original branch; do not alter Parshin or reprove homogeneous prime avoidance.

**Acceptance:** committed uncompiled source candidate. No Lean/Lake/CI or kernel claim.


## Iteration 18 — unconditional ORIGINAL ordered-pair open cover (U)

**Starting head:** \`b0dea57a37e5433327f5caffb99039633350d65d\`.
**New code commit:** \`3ad3d804181db1c7c2b3a7d04043b9cc56960a8e\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricPairOpenCover.lean\`.

### Bisected leaf and actual amendment

S1c must distinguish two statements that were previously conflated:
(1) for every scheme point of original B its two projection points belong to *some* common affine curve U (iteration 17), versus (2) the true *scheme-open loci* on B defined by that condition form a cover. This iteration constructs for EVERY actual affine U of the original complex fibre

\[
 W_U := (\operatorname{pr}_1)^{-1}(U)\cap(\operatorname{pr}_2)^{-1}(U)
 \subset B=X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}.
\]

It proves the original open membership iff both genuine projection points belong to U, proves \`∀b:B,∃U,b∈W_U\`, and derives the literal original Zariski open equality \`⨆_U W_U=⊤\`. It constructs an actual \`B.OpenCover\` with those opens. This is a source-level original geometry theorem; its proof uses prior homogeneous prime avoidance via iteration 17, not another unproved projective avoidance claim.

**Caution:** \`W_U\` is now an actual open cover candidate source, but this source does **not** yet construct an isomorphism between \`W_U.toScheme\` and the separately constructed original affine \`B_U=U×_ℂU\`, and has not proved each \`W_U\` is affine. That is the first missing next leaf. Do not claim quotient gluing before this bridge.

### Remaining gaps after iteration 18

| ID | Exact remaining first producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom audits for all uncompiled source, especially S1c and inherited finite-flat D | U; no current receipt |
| **S1c-common-affine** | Arbitrary original two-point common affine neighborhood via real projective affine morphism | U source, iteration 17 |
| **S1c-open-cover** | Original \`W_U=pr₁⁻¹(U)∩pr₂⁻¹(U)\` and genuine \`⨆_U W_U=⊤\`; actual B.OpenCover | **U source, iteration 18** |
| **S1c-chart-identification** | Prove \`j_U:B_U=U×_ℂU→B\` open immersion and \`range(j_U)=W_U\`; derive \`B_U≅(W_U).toScheme\`, affineness of W_U | **M, next exact leaf** |
| S1d-original-affine-quotient | Transport the actual local invariant \`Spec A_U→Spec(A_U^τ)\` back along true \`B_U≅Spec A_U\`; identify the swap action and diagonal ramification | M |
| S2-descent | Glue genuine local invariant quotient charts with all mixed-chart and restriction overlaps to \`Sym² X\`; construct the actual global quotient map | M |
| S3–S4 | Effective descent of the true finite-flat D, Cartier ideal and universality of degree-two divisor | M |
| I1–I3 | Real original sheaf two-order insertion squares, S6/Cech H¹ and determinant signs/isometry | M |
| M1–M4 | Smooth original O(p) Green metric, canonical Bergman area, Green/jet insertion and theta/Picard isometry | M |
| R1–R4 | Horizontal/vertical/infinite/principal original arithmetic RR | M |
| V1,H1 | Original volume, Hodge/height, numerical positivity Theorems 2,4,5 | M |
| N1–N2 | Same original global Mumford section, node orders and elliptic δ/η/Quillen via dedicated streams | M |
| Z1–Z4 | Real original effective divisors/H0-unit lattice, Green-weighted pole, class estimates, covers/lifts | M |
| D1–D3 | Faltings 2021 genuine plumbing family, moving Green and normalized δ asymptotics | M |

**Acceptance:** code committed to existing \`codex/faltings-branch\`. No Lean/Lake/CI or axiom audit. The next iteration should finish the original \`W_U↔B_U\` affine chart identification, preferably by using Mathlib's open-immersion base-change/image formulas instead of inventing set-theoretic fibre-point lifts.


## Iteration 19 — exact original U×U chart equals actual affine target open W_U (U)

**Starting head:** \`454487bded118a1ac1ba714a8df347157488242a\`.
**New code commit:** \`fa4fc5b3faa79dd88152b00262591c75bce63259\`.
**Source module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricPairChartIdentification.lean\`.

### Bisected missing map and amendment

The previous iteration proved \`⨆_U W_U=⊤\` but left unproved that these loci are the SAME scheme charts as the actual \`B_U=U×_ℂU\` finite-invariant coordinate charts. That difference is crucial: an open cover alone cannot be used for quotient descent unless the chart scheme agrees.

This source adds the pinned **\`Scheme.pullback_map_isOpenImmersion\`** (Mathlib \`AlgebraicGeometry.Pullbacks\`) step for the ACTUAL original map \`j_U:B_U→B\`: rewrite the previous original \`pullback.lift\` as \`pullback.map(i_U,i_U,id_{Specℂ})\`, obtaining true open immersion. Then:
1. Use its TWO real projections to prove \`range(j_U)⊆W_U\`.
2. For the reverse inclusion, restrict \`pr₁,pr₂\` to the ACTUAL original W_U. Their scheme images lie in U, so the pinned \`IsOpenImmersion.lift\` gives actual scheme morphisms \`W_U.toScheme→U.toScheme\`, with the exact factorization equations.
3. Their equality over \`Spec ℂ\` produces a genuine \`W_U.toScheme→B_U\` using \`pullback.lift\`. Verify its composition with j_U is EXACTLY the original W_U open inclusion by TWO scheme projection equalities.
4. Therefore \`range(j_U)=W_U\`, and the pinned \`IsOpenImmersion.isoOfRangeEq\` constructs the actual **scheme isomorphism** \`B_U≅W_U.toScheme\`. Since B_U is affine, the original W_U is actually an **affine open** of B.

This is a precise source-level bridge. It does not silently use set-theoretic lift points to stand for scheme morphisms. It also does not yet produce an actual map from the quotient chart \`Spec A_U^{τ_U}\` to a global Sym² scheme, because that global scheme has not been constructed.

### Remaining gaps after iteration 19

| ID | First missing producer | State |
|---|---|---|
| G-0 | Kernel elaboration, import/axiom audit of iterations 9–19 including base-change/categorical map equivalence | U; unchecked |
| **S1c** | Original common affine neighborhoods and **true affine** \`W_U⊆B\` scheme-open cover, with \`W_U≅B_U=U×_ℂU\` | **U source candidate completed across iterations 17–19**; not certified |
| **S1d quotient atlas map** | Transfer the actual \`Spec Γ(B_U)→Spec(Γ(B_U)^{τ_U})\` along \`B_U≅Spec Γ(B_U)\`, exhibit q_U:B_U→Q_U and the exact \`τ_U\`-invariance, including original diagonal normalization | **M — first next leaf** |
| **S2 actual quotient overlap** | Construct canonical invariant-ring maps for U⊆V and mixed intersections, prove localized quotient structure sheaf glues across W_U∩W_V, including triple cocycles | M |
| S2 global | Form true original scheme \`Sym²(X_C)\`, identify q:B→Sym², prove separated/geometric quotient and diagonal ramification | M |
| S3,S4 | Descend the original real finite-flat universal D/B and Cartier ideal; prove effective universal double divisor on Sym², including collisions | M |
| I1,I2,I3 | Exact original sheaf filtrations, derived H¹/connecting maps, Koszul determinant signs and genuine arithmetic insertion isometry | M |
| M1,M2,M3,M4 | Smooth global normalized original Green O(p) metric, Bergman/Hodge measure, Green/jet insertion and theta/Picard descent | M |
| R1,R2,R3,R4 | Original arithmetic RR horizontal, vertical, infinity, principal-divisor generation | M |
| V1,H1 | Actual Haar/height/intersection/positivity endpoints | M |
| N1,N2 | Global Mumford same-section finite orders, elliptic eta/Quillen delta normalized comparison | M |
| Z1,Z2,Z3,Z4 | Original arithmetic divisor/unit correspondence, actual weighted H0 lattice zeta/class pole/cover geometry | M |
| D1,D2,D3 | 2021 genuine moving semistable family, uniform Arakelov Green and δ/period terms | M |

**Next iteration 20:** finish the original affine quotient chart map and its exact swap invariance, then bisect S2 restriction/gluing. Treat \`A_U^{τ_U}\` as the ACTUAL invariant algebra, not as \`ℂ[s,p]\` unless a genuine original coordinate chart provides that identification.

**Acceptance:** source committed only to existing Faltings branch, no Lean/Lake/CI or kernel proof receipt.


## Iteration 20 — genuine original finite invariant quotient morphism q_U and swap invariance (U)

**Starting head:** \`4786bc69561494f64e40f457978832bcf4c31301\`.
**New source commit:** \`b8504ab0dda17ebf4ebd8159fb3ae1cabfba2563\`.
**Source module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricPairQuotientChart.lean\`.

### Backward bisection, repair and nonclaims

Earlier iterations supplied the *true original* \`B_U=U×_ℂU\`, its exact identification with an actual **affine** open \`W_U⊆B\`, and the finite map of the actual \`Γ(B_U,O)\` ring to its involution-fixed subalgebra \`S_U\`. They had not yet constructed the geometric scheme morphism with the true source \`B_U\`.

This iteration forms
\[
 q_U:B_U\xrightarrow{\mathrm{isoSpec}}
 \operatorname{Spec}\Gamma(B_U,\mathcal O)
 \xrightarrow{\operatorname{Spec}(S_U\hookrightarrow A_U)}
 \operatorname{Spec}S_U.
\]
The original \`IsFinite\` morphism proof follows from the existing finite affine invariant ring and composition with a *genuine scheme isomorphism*. The key additional compatibility is that the ORIGINAL geometric involution \`τ_U:B_U→B_U\` acts trivially on its own fixed subalgebra, at the true \`appTop\` ring-map level; \`Scheme.isoSpec_hom_naturality\` transports this to the actual equality \`τ_U≫q_U=q_U\` **as scheme morphisms**.

This constructs a useful original **finite invariant quotient chart candidate** and map-level order invariance. It is NOT YET a proved categorical/geometric quotient of this action (coequalizer/universal property remains missing), nor a global Sym². Its ramified diagonal relative to true first-jet scheme and mixed-chart gluing also remain open. All new code is U, uncompiled.

### Remaining gaps after iteration 20

| ID | First missing original mathematical producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom audits of new and inherited U sources, particularly \`SymmetricPairChartIdentification\` and \`PairQuotientChart\` | U, unchecked |
| S1c | Genuine original common affine, affine chart identification \`W_U≅B_U\`, and original B affine open cover | U source candidates, iterations 17–19 |
| **S1d chart quotient** | Original finite scheme map \`q_U:B_U→Spec A_U^{τ_U}\`, literal \`τ_U≫q_U=q_U\` from actual sheaf ring action | **U source candidate, iteration 20** |
| **S2a restriction** | For actual original opens U⊆V, compare \`A_V→A_U\` with the two true swaps and restrict it to their invariant algebras; prove functoriality for U⊆V⊆W | **M — next missing algebraic leaf** |
| **S2b localization** | Show the restricted invariant algebras produce the correct quotient open charts on \`W_U∩W_V\` and mixed swap orbits, with exact module-sheaf restriction equivalence | M |
| S2c actual gluing | Construct true global original \`Sym²(X_C)\`, quotient morphism, geometric categorical quotient property and normalization on diagonal | M |
| S3,S4 | Descend genuine original degree-two finite-flat D and Cartier ideal, recover universal effective degree-two divisor incl collision | M |
| I1–I3 | Actual insertion sheaf squares, S6/Čech H¹, connecting maps, Koszul signs and isometry | M |
| M1–M4 | Smooth original global Green O(p), canonical Bergman area, Green/jet determinant norm and theta/Picard descent | M |
| R1–R4 | Horizontal/vertical/infinite/principal-divisor genuine arithmetic RR | M |
| V1,H1 | Original Haar/effectiveness/height/intersection positivity results | M |
| N1–N2 | Original global Mumford/Noether and elliptic/Quillen/eta/delta normalizations, reuse existing separate branches | M |
| Z1–Z4 | Original divisor ↔ H0/unit lattice, class residue/positive pole, uniform tails and real cover geometry | M |
| D1–D3 | Faltings 2021 genuine moving semistable/plumbing geometry, uniform Green and δ | M |

**Next source leaf S2a:** use actual original \`U.ι→V.ι\` restriction schemes and equivariant \`B_U→B_V\`, induce ring restriction \`Γ(B_V)→Γ(B_U)\` and prove it commutes with literal \`τ_V.appTop\`, \`τ_U.appTop\`. Only then restrict to \`A^τ\). Full invariant-localization and scheme-gluing claims cannot be made merely from the existence of this ring map.

**Acceptance:** code committed to original existing Faltings branch, no Lean/Lake/CI/axiom report, no new branch. Neither Faltings 1984 RR nor the 2021 degeneration paper is marked complete.


## Iteration 21 — nested original affine-chart restriction induces true invariant-ring restriction (U)

**Starting HEAD:** \`2716c03a7118c64b738e57b89c9f8e8cb2310e3a\`.
**Code commit:** \`71b1cf7bf4780018413dcc72c9e60b5ea3f2f512\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricPairInvariantRestriction.lean\`.

### Bisection and actual source amendment

This addresses S2a without silently making a global quotient:

1. For any actual curve affine-open inclusion U⊆V, \`Scheme.homOfLE U V\` is a true open immersion and satisfies \`homOfLE≫V.ι=U.ι\`. The source constructs the induced ORIGINAL scheme map \`r_{UV}:B_U=U×_ℂU→B_V=V×_ℂV\` from pinned \`pullback.map\` with both true original projections and the same Spec ℂ base.
2. Scheme-level equations \`r_{UV}≫pr_i=pr_i≫homOfLE\` and \`r_{UV}≫τ_V=τ_U≫r_{UV}\` are proved from pullback universal properties.
3. The already existing **real** \`affineSectionPullbackAlgHom\` produces the \`ℂ\`-algebra hom \`ρ_{UV}:Γ(B_V,O)→Γ(B_U,O)\`, induced by the actual scheme morphism and base compatibility; it is NOT a chosen polynomial substitution.
4. Applying \`appTop\` functoriality to the real scheme-swap equality yields \`ρ_{UV} τ_V^* = τ_U^* ρ_{UV}\`.
5. A generic canonical \`originalInvolutiveFixedSubalgebra_map\` descends any such equivariant algebra hom to fixed subalgebras. Applied here it produces the true original \`Γ(B_V)^{τ_V}→Γ(B_U)^{τ_U}\` coordinate-ring restriction on nested charts.

This is only the S2a nested-inclusions producer. Overlaps U,V with no nesting, restricted localizations and triple cocycles are separate; existence of invariant-ring homomorphisms is not the gluing theorem. Source remains U (not compiled).

### Remaining gaps after iteration 21

| ID | Exact first missing producer | State |
|---|---|---|
| G-0 | Lean elaboration + source-bound kernel/axiom certificates, notably first geometric affine bridge from iterations 17–19 and restriction compatibility here | U, unvalidated |
| S1c | True original common-affine projective pullback, B affine cover W_U, real B_U≅W_U | U source candidates, iterations 17–19 |
| S1d | Real finite original q_U with swap invariance | U source candidate, iteration 20 |
| **S2a nested** | Actual real scheme r_UV, equivariant Γ pullback and literal restriction of true invariant rings | **U source candidate, iteration 21** |
| **S2a triple composition** | Prove \`r_{UV}≫r_{VW}=r_{UW}\`, and exact *ring* \`ρ_{UW}=ρ_{UV}∘ρ_{VW}\` including fixed-ring restriction, identities | **M, first next leaf** |
| **S2b arbitrary overlaps** | Cover and identify true W_U∩W_V and mixed-pair swap-invariant affine refinements; prove invariants localized compatibly | M |
| S2c scheme gluing | Glue local quotient Spec-invariant charts to actual separated Sym², construct real B→Sym² and verify quotient/coequalizer property including ramified diagonal | M |
| S3,S4 | Descend original finite-flat double relative scheme, Cartier line/ideal and universal degree-two divisor | M |
| I1–I3 | Real original two-stage sheaf/Cech/S6 exact squares, H¹, connecting maps, determinant signs, Green norm/base change | M |
| M1–M4 | Global original smooth Hermitian Green O(p), canonical Bergman/Hodge measure, metric insertion/theta curvature/isometry descent | M |
| R1–R4 | Actual horizontal/vertical/infinity/principal arithmetic RR and global generation | M |
| V1,H1 | Genuine Haar/effectiveness, original height/intersection/positivity Theorems 2,4,5 | M |
| N1,N2 | Original same-section Mumford/Noether, elliptic/Quillen/δ normalization, other branches | M |
| Z1–Z4 | Actual original divisor↔H0/unit, class Green-weighted series/positive pole, global Gaussian and covers | M |
| D1–D3 | Real 2021 original semistable plumbing, period matrix, uniform moving Green and δ | M |

**Next iteration 22:** use the already pinned \`Scheme.homOfLE_homOfLE\` to prove triple restriction composition, and the generic algebra \`originalInvolutiveFixedSubalgebra_map\` functoriality on the very same original ring maps. Then bisect the true arbitrary-chart overlap descent. No new branch or Lean/CI.


## Iteration 22 — true original nested invariant-ring restriction triple cocycle (U)

**Starting head:** \`8e4b631c42b9e794a51d9cbb09da8f90efc250db\`.
**Source commit:** \`98127f7b6cfa42f01a9f7a9161b4ed5aaced1f3a\`.
**New Lean module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricPairInvariantCocycle.lean\`.

### Backward bisection and amendment

The iteration-21 nested restriction \`ρ_{UV}:A_V^{τ_V}→A_U^{τ_U}\` is not sufficient for descent unless it respects identities and triple compositions. The new source:
1. Proves generic fixed-subalgebra functoriality and identity for actual equivariant \`ℂ\`-algebra maps, using the original maps and subtype equality (not freely selected cocycle scalars).
2. For real original affine opens U⊆V⊆W, derives \`r_{UW}=r_{VW}∘r_{UV}\` as an equality of actual morphisms \`B_U→B_W\`, by the pre-existing pinned \`Scheme.homOfLE_homOfLE\` and the two real scheme projections.
3. Uses \`Scheme.Hom.comp_appTop\` to prove the full ORIGINAL \`Γ(B_W)→Γ(B_U)\` restriction composition.
4. Restricts the result to the actual fixed rings and proves \`ρ_{UW}=ρ_{UV}∘ρ_{VW}\` as \`ℂ\`-algebra homomorphisms.

This is the **nested-inclusion** 1-cocycle only. Arbitrary original U,V overlaps (not nested), invariant-localization, equalizer/sheaf gluing, geometric quotient representability and diagonal ramification remain explicitly unsolved.

### Remaining gaps after iteration 22

| ID | First missing producer / dependency | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certification of all iteration 9–22 code plus upstream finite-flat D | U source only; no build |
| S1c | Genuine common-affine and original W_U≅B_U affine-open covering | U source candidates 17–19 |
| S1d | Genuine original finite q_U and actual τ-invariance on each B_U | U source candidates 20 |
| S2a | Real original nested r_UV and corresponding equivariant fixed-subalgebra ρ_UV | U source 21 |
| **S2a triple** | Scheme restriction, full section ring restriction, and fixed-ring restriction identity/triple cocycle | **U source added in iteration 22** |
| **S2b overlap** | Construct TRUE arbitrary original \`W_U∩W_V\` scheme overlap and affine refinements, prove invariant-localization restrictions and their compatibility on triple overlaps | **M — first next gap** |
| S2c global Sym² | Effectively glue \`Spec Γ(B_U)^{τ_U}\` to the genuine quotient scheme; exact quotient universal property, normalizations and diagonal ramification | M |
| S3/S4 | Descend the genuine finite-flat original double D and Cartier ideal, universal degree-two effective divisor | M |
| I1/I2/I3 | Original two-order exact insertion diagrams, derived H¹ & connecting maps, true determinant signs and arithmetic base change/norm | M |
| M1/M2/M3/M4 | Original smooth Green sheaf metric, Bergman/Hodge measure, insertion isometry, theta/Picard descent | M |
| R1/R2/R3/R4 | Horizontal/vertical/infinite/principal arithmetic RR generation and genuine normalizations | M |
| V1/H1 | Original Haar/effectivity/height/intersection and Hodge positivity | M |
| N1/N2 | Original global Mumford section, Noether and elliptic δ/eta/Quillen comparisons (dedicated branches) | M |
| Z1–Z4 | Actual section/divisor/unit lattice, class Green-zeta positive pole, Gaussian/reducible estimates and cover geometry | M |
| D1–D3 | Faltings 2021 genuine semistable analytic family and uniform Green/period/δ asymptotics | M |

**Next bisection:** Starting from a pair of genuine curve affine opens U,V, the original W_U∩W_V is itself the product-chart locus for \`U∩V\`, but **U∩V is not automatically one of the chosen affine opens without separatedness**. Use the actual original separated curve (properness) and pinned affine-intersection results. Then prove that the original scheme restrictions induce the correct invariant-ring sheaf gluing on this overlap; a map \`ρ_{UV}\` alone is insufficient. Keep mixed-pair neighborhoods and diagonal behavior explicit.

**Acceptance:** code committed to original branch, no Lean/Lake/CI or theorem-axiom checks; no full 1984 or 2021 theorem marked proved.


## Iteration 23 — every real original pair-chart intersection is an affine original product chart (U)

**Starting branch HEAD:** \`484a4f8f65ea60d4120990622076adb12b4d7816\`.
**Source commit:** \`0601270b46ebedacdd19938bd598d30e870f93c6\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricPairAffineOverlap.lean\`.

### Backward bisection and concrete source amendment

At iteration 22 we had restriction cocycles only for *nested* original affine curve charts. Actual quotient gluing must compare arbitrary opens U,V in the existing original pair cover. The new source resolves the geometric part **without postulating that U∩V is affine**:

1. The real original complex fibre \`X_C→Spec ℂ\` is proper by base change of the original projective arithmetic curve. Hence it is separated, and its terminal morphism \`X_C→Spec ℤ\` is separated. The true diagonal is a closed immersion, hence an affine morphism.
2. The pinned Mathlib \`IsAffineOpen.inf\` for an affine diagonal therefore proves the ORIGINAL curve open \`U∩V\` is affine whenever U,V are original affine opens. Package this true intersection as \`complexFibreOriginalAffineOpen_inf\` with canonical inclusions to both.
3. Prove the actual **scheme-open equality on the original B**, not just rational-point equality:
   \[
      W_U\cap W_V =
      W_{U\cap V},\quad
      W_U=pr_1^{-1}(U)\cap pr_2^{-1}(U).
   \]
   This follows from the two true B projections.
4. Via the iteration-19 ORIGINAL product-chart identification, this yields the actual scheme isomorphism
   \[
     (U\cap V)\times_{\mathbf C}(U\cap V)
       \cong (W_U\cap W_V).toScheme,
   \]
   and proves every W_U∩W_V itself affine.

Thus arbitrary original chart **geometry** reduces to the already drafted nested restriction maps for \`U∩V⊆U,V\`. This does NOT prove the crucial quotient-ring-localization square; invariant functions on the actual overlap may need a nontrivial comparison with localization of the global invariant rings, even though the scheme overlap is affine.

### Remaining gaps after iteration 23

| ID | First absent original producer | Status |
|---|---|---|
| G-0 | Lean/kernel elaboration and axiom certificates for iteration 9–23 source chain and inherited original finite-flat double divisor | U; not checked |
| S1c | Any two original curve scheme points in common affine; real W_U affine open cover and original B_U≅W_U | U source 17–19 |
| S1d | True original finite q_U with actual swap invariance | U source 20 |
| S2a | Original nested invariant-ring restriction ρ_UV and strict triple/identity cocycle | U source 21–22 |
| **S2b actual geometric overlaps** | Show U∩V affine using original separatedness, \`W_U∩W_V=W_{U∩V}\` and real affine product-chart iso | **U source candidate iteration 23** |
| **S2b invariant-localization** | **For \`T=U∩V\`, compare \`A_U^{τ_U}→A_T^{τ_T}←A_V^{τ_V}\` with the actual geometric quotient-open restriction; prove equivariant principal localization, restriction equivalence, triple gluing and correctly handle diagonal stabilizers.** | **M; first remaining quotient gap** |
| S2c global | Assemble true original global separated quotient \`Sym² X_C\`, prove quotient property and correct branch diagonal | M |
| S3,S4 | Descend true finite-flat original D, Cartier ideal and universal degree-two family from B to Sym² | M |
| I1–I3 | Actual two-stage sheaf/derived Cech S6 H0/H1, connecting maps, determinants/graded signs, arithmetic norm isometry | M |
| M1–M4 | Global original Green smooth Hermitian line metric, canonical Bergman measure, Green/jet insertion isometry and theta descent | M |
| R1–R4 | Genuine original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1,H1 | Original volume, theta-height, intersection matrix, effectivity and positivity | M |
| N1,N2 | Original same-section Mumford/Noether and elliptic Quillen/delta/eta normalization | M |
| Z1–Z4 | True original divisor↔H0/unit, weighted Green series/pole and real cover/density geometry | M |
| D1–D3 | True 2021 semistable plumbing, moving Green/period and δ asymptotics | M |

**Next mathematical leaf:** invariant **localization and sheaf gluing** on original overlap T. First prove algebraic lemma for a truly swap-invariant localization by elements of the fixed ring (\`(A^τ)[s^{-1}]≅(A[s^{-1}])^τ\`) with its exact source action; this part is valid without inverting 2. Then attach the actual original W_U∩W_V restrictions using a *produced* invariant principal cover; not every affine overlap is itself principal. Do not confuse abstract module/sheaf cocycles with the represented global Sym² quotient.

**Acceptance:** source committed to existing branch, no Lean compilation, CI or theorem axiom inspection; original global Faltings endpoints are not marked proved.


### Post-iteration-23 static integration audit (no compilation)

After the iteration-23 ledger update, commit \`0cbc00d267a7d9b37ab4ea3324927328e5475c89\` corrected a source-level associativity rewrite in the *iteration-22* original triple-restriction proof. This is an unvalidated source repair, **not** a new mathematical closure.

The exact current original-symmetric subtree added during iterations 17–23 contains **seven Lean files with 56 named theorem/definition declarations**. A fresh branch-tree/source scan found:
- all their direct \`RequestProject.*\` import targets present;
- no new import cycles among those seven modules;
- no literal declaration-level \`sorry\`, \`admit\`, or \`axiom\`;
- matching Lean block-comment open/close markers, and all seven sources end at the expected namespace boundary.

**This is ONLY a lexical/import static audit.** It does not prove the 56 declarations parse or elaborate, does not verify Mathlib lemma application/tactic success, and does not establish kernel/axiom certification. It also does not audit all 7,438 tracked branch-tree entries. At this source-only boundary, G-0 remains open; S2b invariant-localization/gluing remains the first missing quotient producer.


## Iteration 24 — genuine involution-fixed localization at invariant denominators (U)

**Starting branch HEAD:** \`5385a5a448365ab38e9428cf6071b43f7da74924\`.
**Source commit:** \`8772aaf7b357e06ec5c3a9aae1e80780575b6897\`.
**New Lean source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricInvariantLocalization.lean\`.

### Backward bisection and amendment

**Endpoint:** compatibility of the original quotient charts with restrictions to swap-stable Zariski opens. Split this into (A) *algebraic fixed localization at a genuinely invariant denominator*, (B) producing a sufficiently large true original invariant-principal cover, (C) attaching local algebras to the actual geometric restriction, and (D) gluing.

Iteration 24 attacks **A without a quotient assumption**. Let \`A→B\` be a genuine \`IsLocalization.Away s B\` ring extension, and let \`τ_A,τ_B\` be actual \`k\`-algebra automorphisms commuting with the map, with \`τ_A(s)=s\`. Denote actual fixed *subalgebras* \`S=A^{τ_A}\`, \`T=B^{τ_B}\`. New source constructs the literal \`S→T\` and proves the exact pinned \`IsLocalization.Away (s:S) T\` predicate:

1. An inverse to the localized image of the fixed s is itself fixed, because the automorphism fixes s and a unit inverse is unique. Thus s is a unit in T.
2. For a fixed localized fraction t, choose an actual denominator-cleared representative \`t s^n=a\` via \`IsLocalization.Away.surj\`. Equivariance gives equality of \`a\` and \`τ_A(a)\` after localization; \`IsLocalization.Away.exists_of_eq\` provides a further \`s^m\) making the numerator \`s^m a\` literally fixed. Hence every fixed fraction comes from localization of S.
3. Equality of fixed numerators after localization obeys the same power-clearance criterion because the witness equality is an equality in the original A ring, not the reduced fibre.
4. \`IsLocalization.Away.mk\` therefore gives the actual universal localization, and \`IsLocalization.algEquiv\` yields
\[
    \operatorname{Localization.Away}(s:S)\ \simeq_{S}\ T.
\]

**No division by two, no domain or reducedness assumption** is used in this algebraic step. This is a substantive *general algebraic candidate* rather than an invented symmetric-polynomial chart. It does **not** supply the geometric covering by original invariant denominators and does **not** certify Lean elaboration.

### Remaining gaps after iteration 24

| ID | First missing producer | Status |
|---|---|---|
| G-0 | Pinned Lean elaboration/kernel/axiom audit for iterations 9–24 and upstream original flat double | U, unvalidated |
| S1c | Original common-affine neighborhood, pair-open cover and \`B_U≅W_U\` | U source 17–19 |
| S1d | Original finite invariant q_U and true swap action | U source 20 |
| S2a | Nested original affine restriction, original equivariance and triple cocycles | U source 21–22 |
| S2b geometry | Original affine overlap \`W_U∩W_V=W_{U∩V}\` and restriction product-chart iso | U source 23 |
| **S2b-A** | Algebraic invariant localization for a TRUE equivariant \`IsLocalization.Away s\` with s fixed, including \`(A^τ)[s^{-1}]≅(A[s^{-1}])^τ\` | **U source added iteration 24** |
| **S2b-B** | **Produce actual swap-invariant principal affine neighborhoods/refinements of the full original product-chart overlap** \`W_U∩W_V\`, with denominators in the original fixed ring (not arbitrary noninvariant denominators) | **M — first next leaf** |
| S2b-C | Identify those localized invariant charts with genuine original structure-sheaf restriction maps under \`B_T→B_U\`; establish restriction comparison and triple cocycles | M |
| S2c | Glue represented original local quotients to actual \`Sym² X_C\`; verify categorical/geometric quotient and full diagonal ramification | M |
| S3–S4 | Descend true original finite-flat D, Cartier ideal, universal effective degree-two divisor | M |
| I1–I3 | Original determinant insertion H⁰/H¹/S6 squares and signs/base change/norm | M |
| M1–M4 | Global smooth original Green O(p), Bergman area and metric insertion/theta descent | M |
| R1–R4 | Actual horizontal/vertical/infinite/principal arithmetic RR | M |
| V1,H1 | True Haar, Hodge/height and component intersection/effectivity/positivity | M |
| N1,N2 | Same original Mumford section/Noether and elliptic η/δ/Quillen constants | M |
| Z1–Z4 | Original divisor/H0-unit lattice, arithmetic class zeta pole and covering geometry | M |
| D1–D3 | Genuine semistable 2021 family and moving Green/period/δ asymptotics | M |

**Next iteration:** use the already constructed \`τ_U\` and actual coordinate ring \`A_U\` to prove that a norm-like invariant \`h\cdot τ_U(h)\` yields a principal open stable under the ORIGINAL swap; show the corresponding sheaf restriction is an actual localization on affine \`B_U\`. The cover of arbitrary invariant opens will still require a finite-orbit avoidance argument and is not automatic. Do not assert effectivity of the global quotient until the actual principal-cover and gluing comparison are produced.

**Acceptance:** new source committed to existing branch only, no Lean/Lake/CI/kernel or axiom proof receipt.


## Iteration 25 — actual original swap-stable affine basic opens from orbit norms (U)

**Starting head:** \`d4d39ed82de9d4f6974d3c86e7132fffbf0eca3c\`.
**Lean source commit:** \`d76f7c4a0f3111dbc45c108707eef14fa43ee5fd\`.
**New source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricInvariantNormOpen.lean\`.

### Backward bisection and source amendment

**S2b-B** starts by constructing actual invariant-principal opens, before proving they cover arbitrary original overlap. For real original affine \`U⊆X_C\`, use the already constructed \`B_U=U×_ℂU\`, its genuine scheme involution \`τ_U\` and its true section ring \`A_U=Γ(B_U,⊤)\`. For **every genuine a∈A_U**, iteration 25 constructs the ACTUAL fixed regular function
\[
   N_\tau(a)=a\,\tau_U^*(a)\in A_U^{\tau_U}.
\]
It then constructs the *true scheme-open* \`D(Nτ(a))\`, with its literal equality
\[
 D(N_\tau(a))=D(a)\cap\tau_U^{-1}D(a).
\]
This proves the open is swap-stable, including nilpotent/ nonclosed scheme points, without assuming existence of Sym² or equating genus-g affine charts with ℂ[x]. Pinned \`IsAffineOpen.basicOpen\` on actual affine B_U proves this is an affine open, while pinned \`isLocalization_away_of_isAffine\` supplies the **actual structure-sheaf** localization
\[
 A_U\to\Gamma(B_U,D(N_\tau(a)))
\]
at the same fixed norm.

The module does not assert an arbitrary original overlap is covered by such invariant principal opens. Proving this requires producing an a whose principal basic open stays inside the target invariant open and contains the **whole finite orbit** {p,τ(p)}. That is an actual prime-avoidance/affine open basis problem, not an automatic consequence of \`N_\tau\`.

### Remaining gaps after iteration 25

| ID | First missing producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom verification for iterations 9–25 and inherited universal finite-flat geometry | U, unchecked |
| S1c | Original common-affine and W_U≅B_U covering | U sources 17–19 |
| S1d | Original finite q_U and genuine swap invariance | U source 20 |
| S2a | Nested original invariant ring restriction and triple cocycle | U source 21–22 |
| S2b geometry | True separated-curve affine intersections and original pair-chart overlap isomorphism | U source 23 |
| **S2b-A** | Fixed-element \`IsLocalization.Away\` and canonical invariant-localization equivalence | U source iteration 24 |
| **S2b-B1** | True original norm \`Nτ(a)\`, exact basic-open intersection and stability, actual sheaf localization on \`B_U\` | **U source iteration 25** |
| **S2b-B2** | **Finite-orbit avoidance:** given arbitrary original swap-invariant open O and p∈O, choose actual a with p and τ(p) in D(a) and D(a)⊆O, so p∈D(Nτ(a))⊆O; prove an invariant-principal cover | **M, first next leaf** |
| S2b-C | Construct the induced original restricted scheme swap \`τ|_{D(Nτ(a))}\`, prove compatible original section algebra involution and apply iteration-24 localization with actual sheaf maps | M |
| S2b-D | Prove original overlap invariant sheaves and triple quotient-chart gluing | M |
| S2c | Actual global Sym² quotient scheme and diagonal normalization | M |
| S3,S4 | Universal original finite-flat double D/ordered base descends with true Cartier ideal and degree-two universal property | M |
| I1–I3 | Original two-step insertion sheaf/Cech/S6 H0-H1, determinant sign/norm diagrams | M |
| M1–M4 | Global smooth original Green O(p), canonical Bergman/Hodge area, metric insertion and theta descent | M |
| R1–R4 | Horizontal/vertical/infinity/principal arithmetic RR geometry | M |
| V1,H1 | Original Haar, Hodge/theta-height and component intersection/positivity | M |
| N1,N2 | True original Mumford/Noether and elliptic Quillen δ/η normalizations via dedicated branches | M |
| Z1–Z4 | Original global divisor↔H0/unit, class lattice zeta pole, Gaussian/reducibles, covers | M |
| D1–D3 | True Faltings 2021 semistable/plumbing family and uniform Green/period/δ | M |

**Next bisection S2b-B2:** inspect Mathlib's ordinary affine \`Spec\` finite-prime-avoidance and basic-open neighborhood lemmas, rather than repeating the already proved *homogeneous* projective avoidance. If no suitable pinned producer exists, prove from actual ideal \`I(Z)=\{f:D(f)⊆O\}\` and finite prime avoidance to separate the entire two-point orbit. Distinguish the Zariski topology on the scheme from the analytic topology of complex rational points.

**Acceptance:** new Lean source committed to existing branch; no compiler, CI, axiom report or proof acceptance. Original global quotient is not claimed complete.


## Iteration 26 — actual fixed norm from TWO-ideal avoidance (U)

**Starting head:** \`607b1767385662cff2db9c928a8a1ba442467303\`.
**Source commit:** \`7efbcb578527b1df74538af80a4bb1fd9acd3a7d\`.
**New source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricFiniteOrbitAvoidance.lean\`.

### Backward bisection and amendment

The missing S2b-B2 source was not simply the algebraic norm: one must select a numerator whose **entire transposition orbit** stays nonvanishing at the point. The new *general* algebraic producer avoids any field-cardinality or reducedness assumption. For any actual involution τ of a commutative k-algebra A, a τ-stable ideal J and a prime P such that J⊈P:
1. Let Q=τ^{-1}P. Since J is τ-stable and τ²=id, J⊈Q as well.
2. Apply pinned **\`Ideal.subset_union\`**: if every element of J lay in P∪Q then J would lie in P or Q. Consequently choose an actual a∈J outside both ideals.
3. Its literal \`n=a⋅τ(a)\` is τ-fixed and stays in J because a∈J. Since P is prime and neither a nor τ(a) is in P, \`n∉P\`.
4. Package n as an element of the actual original fixed \`Subalgebra\`; the source theorem \`originalInvolutiveStableIdeal_exists_fixedNorm\` retains both \`n∈J\` and \`n∉P\`.

This is the two-orbit prime-avoidance mathematical producer for the needed invariant principal cover. Unlike the homogeneous projective avoidance from iteration 17, this is *ordinary ring-ideal* avoidance on actual affine coordinate rings. No inverse of 2 or assumption that the prime P itself is swap-stable.

### Remaining gaps after iteration 26

| ID | First missing producer | Status |
|---|---|---|
| G-0 | Lean kernel/axiom verification of all current U sources, including original D finite-flat | U; no compilation |
| S1c/S1d | Actual original affine product cover and genuine local finite invariant quotient q_U | U source 17–20 |
| S2a | Nested original equivariant restrictions and strict triple cocycle | U source 21–22 |
| S2b geometry | Original arbitrary affine intersections and overlap source chart | U source 23 |
| S2b-A | Actual algebraic fixed localization at a true invariant denominator | U source 24 |
| S2b-B1 | Actual original norm-stable principal open and genuine sheaf localization | U source 25 |
| **S2b-B2 algebra** | Two-ideal avoidance to construct a genuine n∈A^τ∩J outside any P with J⊈P, even when P and τ^{-1}P are distinct | **U source, iteration 26** |
| **S2b-B2 geometry** | **For an arbitrary actual swap-stable open O⊆B_U**, construct its ideal J(O) of functions whose basic opens lie in O; prove it is τ-stable, not contained in the prime of any p∈O, and apply the new norm avoidance. Obtain a true original invariant-principal cover of O | **M — first next leaf** |
| S2b-C | Restricted original scheme involution on each invariant basic open, equivariant genuine sheaf ring localization and comparison with the fixed-algebra localization theorem | M |
| S2b-D/S2c | Effective original invariant-ring sheaf gluing on all W_U overlaps; representable global Sym², quotient and diagonal ramification | M |
| S3,S4 | Genuine universal finite-flat D and original Cartier ideal descend, universal degree-two divisor | M |
| I1–I3 | Original determinant insertion sheaf/S6/Čech H0/H1/sign/norm comparison | M |
| M1–M4 | Smooth original Green O(p), Bergman/Hodge measure and theta/Picard metric descent | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1,H1 | Original Haar/effectiveness, Hodge/height and component geometry | M |
| N1,N2 | Same-section original Mumford/Noether and elliptic δ/η/Quillen normalizations | M |
| Z1–Z4 | Original divisor/H0/unit zeta geometry, fixed-class pole, Gaussian estimates, cover maps | M |
| D1–D3 | True 2021 semistable plumbing, moving Green/period/δ | M |

**Next iteration 27:** form the actual ideal of sections supported away from the closed complement of a genuine stable open \`O\` using \`Scheme.basicOpen\`; pinned \`Scheme.basicOpen_add_le\`, \`basicOpen_mul\`, \`IsAffineOpen.exists_basicOpen_le\`, and \`Scheme.map_PrimeSpectrum_basicOpen_of_affine\` should establish all needed hypotheses. Attach the real original coordinate swap and prove \`O=⨆\{D(n):n∈A^τ,\,D(n)⊆O\}\`, not merely a pointwise orbit condition. Global quotient sheaf gluing remains independent.

**Acceptance:** committed U source to existing branch. No Lean/Lake/CI or kernel/axiom proof claim.


## Iteration 27 — full TRUE invariant-principal Zariski cover of arbitrary original swap-stable open (U)

**Starting head:** \`08589d05cc718e8bd42d1d3eb5fa636af657960f\`.
**Source commit:** \`ff8a2e4b7dc339add2cc28c414c0f67397453a00\`.
**New source module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricInvariantOpenCover.lean\`.

### Backward bisection and source-level repair

The previous general-algebra orbit avoidance needed the ACTUAL original geometric ideal and the bridge from arbitrary original scheme points to their affine prime ideals. The new source constructs all missing leaves in one localized theorem chain:

1. For any scheme X and actual open O, define the literal IDEAL
\[
 J_X(O):=\{a\in\Gamma(X,\mathcal O_X):D(a)\subseteq O\}.
\]
Pinned \`Scheme.basicOpen_zero\`, \`basicOpen_add_le\`, \`basicOpen_mul\` prove zero/additive/ideal-multiplication closure. This is not an assumed ideal nor a hand-selected finite polynomial subspace.
2. On the genuine original \`B_U=U×_{\mathbf C}U\`, with actual scheme swap \`τ_U\`, prove \`τ_U^*J(O)\subseteq J(O)\` when \`τ_U^{-1}(O)=O\`, directly from the original section pullback and true \`Scheme.preimage_basicOpen_top\`.
3. For EVERY **underlying scheme point** \`p∈O\` (not just complex rational points), pinned \`IsAffineOpen.exists_basicOpen_le\` supplies a TRUE regular section \`a∈J(O)\` nonvanishing at p. Transfer membership via pinned \`Scheme.map_PrimeSpectrum_basicOpen_of_affine\` into the actual prime \`P_p=(B_U.isoSpec.hom p).asIdeal\`, proving \`J(O)⊈P_p\`.
4. Invoke the generic two-ideal finite-orbit avoidance of iteration 26 to obtain an ACTUAL invariant \`n∈A_U^{τ_U}\`, \`n∈J(O)\`, \`n∉P_p\`, thus \`p∈D(n)⊆O\`.
5. Take the Zariski union to obtain the literal ORIGINAL SCHEME-OPEN EQUALITY
\[
  O=\bigcup_{\substack{n\in A_U^{\tau_U}\\D(n)\subseteq O}}D(n).
\]
Each \`D(n)\` is a true stable affine basic open and an actual localization of the original coordinate algebra by iteration 25. This proves the **geometric invariant-principal covering property at source level**. It does **not** by itself identify invariant sheaf localizations: the additional restricted-swap action and comparison with iteration 24 remain to be attached.

### Remaining gaps after iteration 27

| ID | First absent original producer | State |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certification of iterations 9–27 source and original finite-flat D | U; unchecked |
| S1c/S1d | True original common-affine W_U≅U×U cover and real local finite q_U | U 17–20 |
| S2a | Real equivariant nested invariant-ring restrictions and strict triple cocycle | U 21–22 |
| S2b geometry | Original separated-curve affine intersection W_U∩W_V and its genuine product chart iso | U 23 |
| S2b-A | General universal invariant localization away from an actual fixed denominator | U 24 |
| S2b-B1 | Genuine original norm-principal affine open and original sheaf localizations | U 25 |
| S2b-B2 algebra | Two-ideal prime avoidance yields actual invariant norm in any τ-stable ideal | U 26 |
| **S2b-B2 geometry** | \`J_X(O)\` ideal, equivariance, prime detection of any point and ACTUAL invariant-principal cover of every original swap-stable open O⊆B_U | **U source added iteration 27** |
| **S2b-C1** | **Construct the true restricted scheme swap on \`D(n).toScheme\` for invariant n and prove its action on original localized \`Γ(B_U,D(n))\` intertwines the original global \`τ_U^*\`** | **M — next first leaf** |
| S2b-C2 | Attach iteration-24 fixed localization to that actual restricted source, yielding canonical localization of the *original quotient chart ring* and compare true quotient-open restrictions | M |
| S2b-D | Gluing of the actual quotient schemes and their structure sheaves across arbitrary W_U overlaps and triple cocycles | M |
| S2c | Genuine separated \`Sym² X_C\`, quotient/coequalizer property and diagonal ramification | M |
| S3/S4 | Descend true original finite-flat D and Cartier ideal, prove universal degree-two divisor and insertion geometry | M |
| I1–I3 | Real original insertion sheaf / Cech S6 H⁰/H¹ exact squares, connecting maps, determinants and metric isometry | M |
| M1–M4 | Global original smooth Green O(p), canonical Bergman area, metric insertion and theta descent | M |
| R1–R4 | Original arithmetic RR horizontal, vertical, infinite and principal generation | M |
| V1/H1 | Original Haar volume, Néron–Tate/theta, Hodge and component-intersection positivity | M |
| N1/N2 | True original same-section Mumford/Noether, elliptic Quillen δ/eta comparison | M |
| Z1–Z4 | Original effective divisor ↔ H⁰/unit, weighted class lattice pole, cover pushforwards | M |
| D1–D3 | Faltings 2021 actual semistable plumbing, moving Green, period and δ normalization | M |

**Next bisection S2b-C1:** use pinned \`IsOpenImmersion.lift\` and the equality \`τ_U^{-1}D(n)=D(n)\` to construct the restriction of the *existing* original \`τ_U\` as a true automorphism of \`D(n).toScheme\`, then derive action equivariance on the ACTUAL sheaf restriction map. In particular, do not replace \`Γ(B_U,D(n))\` by an abstract ring and declare an involution without its original scheme action.

**Acceptance:** source U committed to existing branch. No Lean/Lake/CI/kernel validation; quotient gluing and all paper-level Faltings endpoints remain open.


## Iteration 28 — restricted TRUE original scheme involution and exact sheaf ring action (U)

**Starting head:** \`2510c5f6480b124b0903a885657721a00fe90fe3\`.
**Source commit:** \`a93f0897075eacecda3c212f01575f102a8006c3\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricRestrictedSwap.lean\`.

### Backward bisection and real original-source repair

S2b-C1 needs more than the ring-theoretic assertion "there exists an involution after localization": the ORIGINAL curve's true sheaf restriction map must be equivariant for that exact involution. Iteration 28 proves the following source-level chain:

1. For a genuine scheme endomorphism \`τ:X→X\` and an actual stable scheme open \`O\` with \`τ⁻¹O=O\`, the image of the real morphism \`O.ι≫τ\` lies in the range of the original open immersion \`O.ι\`. Pinned \`IsOpenImmersion.lift\` gives the unique *scheme morphism* \`τ_O:O.toScheme→O.toScheme\`, with \`τ_O≫O.ι=O.ι≫τ\`.
2. For an ORIGINAL involution \`τ²=id\`, cancel the actual monomorphism \`O.ι\` to prove \`τ_O²=id\` on the full scheme, including nilpotents.
3. Apply literal contravariant \`Scheme.Hom.comp_appTop\` to the original commutative square: for ALL actual original sections \`a∈Γ(X,⊤)\`,
\[
       (O.ι)^*(τ^*a)=τ_O^*((O.ι)^*a).
\]
4. Specialize to \`X=B_U=U×_{\mathbf C}U\` and the actual original norm-principal \`O=D(N_\tau(a))\` from iteration 25. Since \`τ_U^{-1}O=O\` was already sourced, this constructs a TRUE restricted original scheme swap \`τ_{U,O}\` and an exact sheaf-ring equivariance equation on \`Γ(B_U,O)\`.

This is S2b-C1 source-closed. It does not yet construct a compatible \`ℂ\`-algebra equivalence on the actual localized section ring, nor instantiate the generic fixed-localization algebra comparison to yield the canonical quotient-open sheaf comparison. Those are the next narrow mathematical leaves.

### Remaining gaps after iteration 28

| ID | Actual first missing producer | State |
|---|---|---|
| G-0 | Compiler/kernel/axiom receipts for iterations 9–28 and original universal finite-flat D | U; not compiled |
| S1c/S1d | Original U×U cover, affine ring, actual local finite q_U | U 17–20 |
| S2a/S2b-geometry | Original nested invariant restriction/cocycle, arbitrary affine overlap | U 21–23 |
| S2b-A | Generic equivariant fixed localization away from true invariant denominator | U 24 |
| S2b-B | Original invariant norm principal open, two-ideal orbit avoidance, full invariant-principal Zariski cover | U 25–27 |
| **S2b-C1** | Actual scheme involution restricted to D(n) and its exact \`Γ\` sheaf pullback/restriction equivariance | **U source iteration 28** |
| **S2b-C2** | **Derive the exact ℂ-algebra involution on \`Γ(B_U,D(n))\` from \`τ_{U,O}\`; install original section restriction as algebra map and pinned \`IsLocalization.Away\`, then instantiate iteration-24 localization theorem.** | **M; next first leaf** |
| S2b-C3 | Identify corresponding quotient chart basic opens \`Spec(A_U^τ)[n^{-1}]\` and prove actual original geometric pullback/restriction square | M |
| S2b-D/S2c | Full original quotient-sheaf equalizer/descent across W_U∩W_V, effective gluing to separated Sym², quotient property and ramified diagonal | M |
| S3/S4 | True finite-flat original universal double D descends with its Cartier ideal and universal effective degree-two property | M |
| I1–I3 | Actual original sheaf insertions, derived Cech/S6 H⁰/H¹ connecting maps, determinant signs/metric isometry | M |
| M1–M4 | Global original Green O(p) smooth Hermitian metric, canonical Bergman/Hodge measure, theta/insertion comparison | M |
| R1–R4 | Original arithmetic RR horizontal/vertical/infinite/principal | M |
| V1/H1 | Actual Haar/effectiveness/Hodge/theta-height/vertical intersection positivity | M |
| N1/N2 | Original global Mumford/Noether same section, elliptic η/δ/Quillen constants | M |
| Z1–Z4 | Original divisor/H⁰/unit lattice and zeta class pole/cover geometry | M |
| D1–D3 | True Faltings 2021 semistable plumbing, moving Green/period/δ asymptotics | M |

**Next iteration 29:** rely on the actual original \`τ_{U,O}.appTop\` (now constructed) and \`τ_U≫f_B=f_B\` to prove scalar compatibility for the localized ℂ-algebra, then the real sheaf restriction map \`Γ(B_U,⊤)→Γ(B_U,O)\` commutes with both involutions. The pinned \`isLocalization_away_of_isAffine\` and iteration-24 invariant-localization theorem should then produce canonical exact \`A_U^{τ_U}[n^{-1}]≅Γ(B_U,O)^{τ_{U,O}}\`. Do not count this comparison as discharged merely because the generic theorem exists.

**Acceptance:** source committed to existing branch; NO Lean/Lake/CI, theorem elaboration or kernel/axiom verification. No Faltings paper-level theorem is marked complete.


## Iteration 29 — true localized original ℂ-algebra involution and equivariant restriction (U)

**Starting branch HEAD:** \`e0cabadd011124004c2a438442cb4d699d546c9d\`.
**New source commit:** \`dafe61262f1455a2e7a02773bca6cbff6192580a\`.
**New Lean module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricLocalizedAlgebraSwap.lean\`.

### Bisection and source amendment

The preceding true \`τ_{U,O}:O.toScheme→O.toScheme\` was a **scheme** involution with exact equivariance of ring maps, but the iteration-24 fixed-algebra localization theorem requires actual **ℂ-algebra involutions** on both source and target. The new source explicitly constructs that original local attachment:

1. For original invariant norm open \`O=D(Nτ(a))⊆B_U\`, define the *actual* \`O.toScheme→Spec ℂ\` by the original open inclusion \`O.ι\` and the already constructed original \`B_U→Spec ℂ\`.
2. From \`τ_{U,O}≫O.ι=O.ι≫τ_U\` and \`τ_U≫f_B=f_B\`, deduce the restricted scheme swap also lies **over Spec ℂ**.
3. Construct the true local section ℂ-algebra \`Γ(O,⊤)\` from that actual structure morphism, not by stipulating a field action on an abstract localization.
4. Use the involution \`τ_{U,O}²=id\` to construct \`IsIso\`, its true bijective \`appTop\` ring map and an actual \`ℂ\`-algebra equivalence \`τ_{U,O}^*:Γ(O,⊤)≃ₐ[ℂ]Γ(O,⊤)\`. Scalar compatibility follows from original \`Spec ℂ\` base commutativity.
5. Construct the ORIGINAL sheaf restriction as \`affineSectionPullbackAlgHom\`, which retains the same ℂ scalar maps. Apply iteration 28's original \`appTop\` square to prove its equivariance as an equality of *ℂ*-algebra maps on every original regular section.

This source drafts the **ℂ-algebra structure and equivariance** input for the next universal fixed localization bridge; it does not yet prove that the exact pair of scalar/algebra structures matches the pinned \`IsLocalization.Away\` algebra instance, nor produce the resulting quotient invariant sheaf equivalence.

### Remaining gaps after iteration 29

| ID | First missing producer | State |
|---|---|---|
| G-0 | Focused Lean kernel/axiom certification of iterations 9–29, upstream original D finite-flat and original base-change | U; unvalidated |
| S1c/S1d | Genuine original finite local q_U and affine product cover | U 17–20 |
| S2a/S2b geom | Nested original fixed ring restrictions and cocycles; affine arbitrary overlaps | U 21–23 |
| S2b-A | Universal fixed ring localization for actual equivariant \`IsLocalization.Away\` | U 24 |
| S2b-B | Original invariant norm basic opens, full invariant-principal cover via actual point ideals | U 25–27 |
| S2b-C1 | Original restricted scheme involution, true sheaf restriction ring equivariance | U 28 |
| **S2b-C2 algebra** | Original \`ℂ\`-algebra of local sections, actual local \`AlgEquiv\`, exact equivariant \`Γ(B_U,⊤)→Γ(O,⊤)\` algebra map | **U source added iteration 29** |
| **S2b-C2 localization** | **Install the original \`Algebra Γ(B_U,⊤) Γ(O,⊤)\` via genuine section restriction and the \`IsScalarTower ℂ\` coherence, identify exact \`IsLocalization.Away Nτ(a)\` instance; apply iteration-24 generic theorem to derive \`(A_U^{τ_U})[Nτ(a)^{-1}]≅Γ(O,⊤)^{τ_{U,O}}\`** | **M — first next leaf** |
| S2b-C3/D | Identify true quotient \`Spec(A_U^{τ_U})\` principal open and its pulled-back original scheme restriction, prove overlap/triple comparison and structure sheaf gluing | M |
| S2c | Real separated global Sym² scheme, categorical quotient property and diagonal ramification | M |
| S3/S4 | Original finite-flat universal double D descends with Cartier ideal and universal effective divisor | M |
| I1–I3 | Original determinant insertion sheaf/Cech/S6 H⁰/H¹ exactness, connecting maps/signs/norm isometry | M |
| M1–M4 | Original smooth global Green O(p), canonical area, insertion isometry and theta/Picard descent | M |
| R1–R4 | Original arithmetic RR horizontal/vertical/infinity/principal | M |
| V1/H1 | Original Haar/effectivity/Hodge/height/component-intersection positivity | M |
| N1/N2 | Genuine global Mumford/Noether same-section and elliptic eta/δ/Quillen normalizations | M |
| Z1–Z4 | Actual original divisors↔H⁰/unit, class lattice Green zeta/pole, cover geometry | M |
| D1–D3 | Original 2021 semistable plumbing, true moving Green/period/δ | M |

**Next iteration 30:** connect the exact true original sheaf \`appTop\` restriction map to its finite localization at the actual fixed norm. Derive the required scalar-tower coherence from the same \`Spec ℂ\` commuting square (do not pass it as an artificial new field), then instantiate the generic fixed-localization result with the literal restricted original \`τ_{U,O}\` automorphism from this iteration.

**Acceptance:** code committed directly to original branch; no Lean/Lake/CI, theorem elaboration or axiom check. All proposed proofs remain U.


## Iteration 30 — actual original invariant quotient sheaf localization comparison (U)

**Starting HEAD:** \`3f37eb3517587988db11326f9bbce1fe00daa1ca\`.
**New source commit:** \`8bda4f640a08be1c1a87544ea305b0465c6fc3f6\`.
**Lean module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricOriginalFixedLocalization.lean\`.

### Bisection, actual source integration and precise boundary

The earlier iterations had a correct *generic candidate* \`(A^τ)[s^{-1}]≅(B^σ)\` whenever \`A→B\` was an equivariant localization, and independently had the genuine localized original \`Γ\` ring, its scheme involution and its scalar action. **The missing edge was not mathematics of generic fractions but the SAME true original algebra map.**

The new source connects these specific originals, with no free replacement of the original curve's sheaf:

1. Retain \`A_U=Γ(B_U,⊤)\`, \`L=Γ(D(n).toScheme,⊤)\`, the ACTUAL ring map \`O.ι.appTop.hom:A_U→L\` and \`n=Nτ(a)∈A_U^τ\`. The source defines \`Algebra A_U L\` from the EXACT original sheaf restriction map.
2. The original geometric \`Spec ℂ\` square and the pinned \`affineSectionScalarMap_pullback\` prove the exact \`IsScalarTower ℂ A_U L\` instance. This avoids an independently stipulated scalar action.
3. Pinned \`isLocalization_away_of_isAffine\` is applied to \`O=D(n)\` on the **actual affine original B_U**. The result is genuine \`IsLocalization.Away (n:A_U) L\`, with the real source section map, not an artificial localization ring.
4. The iteration-29 actual restricted \`ℂ\`-algebra involution and exact equivariance supply \`τ_L((O.ι)^*b)=(O.ι)^*(τ_U b)\` for every original b.
5. Instantiate the iteration-24 universal fixed-localization theorem to obtain the actual original \`S=A_U^{τ_U}\`, \`T=L^{τ_L}\` and the canonical S-algebra equivalence:
\[
      \bigl(A_U^{\tau_U}\bigr)[n^{-1}]
       \;\simeq_{A_U^{\tau_U}}\;
      \Gamma(D(n).toScheme,\mathcal O)^{\tau_L}.
\]

This is a *source-level construction of the exact original quotient chart's invariant-localization interface*. It is still **U, not elaborated or axiom checked**. In particular, it does **not** yet establish that the resulting \`Spec S[n^{-1}]\` is the image of the original invariant open in a global quotient: the geometric cartesian square and gluing across \`W_U∩W_V\` remain open. Nor does it provide genuine diagonal branch normalization or universal descent of the finite-flat double divisor.

### Remaining gaps after iteration 30

| ID | Exact unresolved producer | State |
|---|---|---|
| G-0 | **Lean/kernel/axiom validation** of current source-only chain, particularly general fixed localization and original scalar tower | U, no compiler run |
| S1c/S1d | Original common-affine product cover and finite local q_U with genuine swap | U 17–20 |
| S2a | Original nested fixed ring restrictions and triple functoriality | U 21–22 |
| S2b-geometry | Original arbitrary affine overlap and true pair scheme chart | U 23 |
| S2b-A | Generic invariant localization at an actual fixed denominator | U 24 |
| S2b-B | Genuine original norm-principal affine opens, orbit prime avoidance and their full invariant cover | U 25–27 |
| S2b-C1 | Actual restricted original scheme involution and sheaf ring equivariance | U 28 |
| S2b-C2 scalar | Local original ℂ-algebra involution and exact equivariant ℂ-algebra restriction | U 29 |
| **S2b-C2 invariant sheaf** | Original sheaf scalar tower and canonical \`(A_U^τ)[n^{-1}]≅Γ(D(n))^{τ}\` with the ACTUAL original scheme restriction map | **U source added iteration 30** |
| **S2b-C3 geometric** | **Construct actual quotient basic-open morphism \`Spec S[n^{-1}]→Spec S\`, prove the square with original \`D(n).toScheme→B_U\` is Cartesian and the swap-stable principal image has the quotient-open universal property** | **M — first next leaf** |
| S2b-D/S2c | Glue actual invariant quotient schemes and their structure sheaves across arbitrary original W_U∩W_V, prove separatedness, quotient universal property and diagonal ramification | M |
| S3/S4 | Effectively descend original finite-flat D and Cartier ideal, prove universal effective degree-two divisor | M |
| I1–I3 | Original two-order insertion sheaf/Cech/S6 H⁰/H¹, determinant sign/norm and arithmetic base-change | M |
| M1–M4 | Global original Green smooth Hermitian O(p), canonical Bergman/Hodge area, theta/Picard metric descent | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1/H1 | Original Haar/effectivity/Hodge/height/component intersection positivity | M |
| N1/N2 | Same original global Mumford/Noether, normalized elliptic η/δ/Quillen via separate branches | M |
| Z1–Z4 | Original divisor↔H0/unit and lattice zeta class pole, cover geometry | M |
| D1–D3 | True Faltings 2021 semistable/plumbing family, moving Green and period/δ | M |

**Next iteration 31:** derive the actual original **cartesian quotient principal-open square** from the iteration-30 ring equivalence and the pinned affine \`pullbackSpecIso\` / localization base-change facts. On the original overlap \`W_U∩W_V\`, refine both sides by the genuine invariant principal covers and prove their scheme maps agree on intersections before gluing. Do not infer the global quotient merely from the local invariant localization formula.

**Acceptance:** code committed to existing original branch only; no Lean/Lake/CI, kernel or standard-axiom certification. The 1984 and 2021 Faltings endpoints remain unproved.


### Post-iteration-30 static source audit (NOT proof certification)

At the exact iteration-30 branch snapshot \`53e7f5e1ed1fc6aa5412cccf185c8ef7e4789d89\`, the seven newly added original-symmetric modules (iterations 24–30) comprise **39 named Lean declarations**, distributed 3 / 7 / 3 / 5 / 8 / 9 / 4 by module in filename order. A source-bound static scan confirmed:
- all direct \`RequestProject.*\` import targets are present on this branch;
- none of the seven new modules forms a direct import cycle within the new subtree;
- no explicit declaration-level \`sorry\`, \`admit\`, or \`axiom\` appears in them;
- block-comment delimiters balance and all seven namespace closures are present.

These statements provide only **static source hygiene**. No parser, elaborator, tactic interpreter, Lean kernel, Lake build, \`#print axioms\` or CI job has run. In particular, the exact Mathlib version, definitional equalities at original \`Γ\`-restriction instances, and dependent \`letI\` elaborations in iteration 30 are **unverified**. The module \`ComplexFibreOriginalSymmetricOriginalFixedLocalization.lean\` is a proof candidate, not an accepted integration checkpoint.

**Full remaining mathematical frontier unchanged since iteration 30:** prove the cartesian original quotient-principal-open square, then original quotient-chart overlaps/gluing and ramification, followed by descent of the true universal degree-two divisor. Independently original determinant insertion, Green metric, arithmetic RR, Noether, divisor zeta and Faltings 2021 moving-family analysis remain open. The cumulative tables at the end of every iteration above remain the authoritative historical gap ledger; none is silently reclassified as certified P by this static audit.


## Iteration 31 — true ORIGINAL cartesian quotient-principal-open square (U)

**Starting HEAD:** \`3e17ab209842b028cef9103644e50ccbe9d19175\`.
**Source commit:** \`d0d6831ca4c033d128f0713aa48661d5ac59199b\`.
**New Lean module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientBasicPullback.lean\`.

### Backward bisection and amendment

The previous boundary S2b-C3 asked that the *genuine original* finite scheme chart
\[
  q_U:B_U=U\times_{\mathbf C}U\to Q_U=\operatorname{Spec}(A_U^{\tau_U})
\]
pull the actual basic open \`D_{Q_U}(n)\` back to the previously constructed true original norm-open \`D_{B_U}(n)\`. Here \`n=a\,\tau_U^* a\in A_U^{\tau_U}\`, with \`A_U=\Gamma(B_U,\mathcal O)\` the **actual** original coordinate ring, not a polynomial fixture.

This iteration constructs the following source-level producers:

1. A generic exact original *open pullback* scheme map \`originalSchemePullbackOpenMap f W V hV\` for a genuine scheme map f:X→Y and literal equality \`f^{-1}W=V\`, using pinned \`IsOpenImmersion.lift\`.
2. Its true scheme-morphism equation and CARTESIAN square \`originalSchemePullbackOpenMap_isPullback\` derived from pinned \`IsOpenImmersion.isPullback\` and the actual open ranges, not a topological-only assertion.
3. For original \`B_U\`, define \`complexFibreOriginalSymmetricQuotientNormBasicOpen\` from the ACTUAL element \`n\` in the fixed ring. Use true source \`q_U=B_U.isoSpec.hom≫Spec.map(S_U↪A_U)\`, pinned \`SpecMap_preimage_basicOpen\` and \`Scheme.map_PrimeSpectrum_basicOpen_of_affine\` to derive
\[
  q_U^{-1}D_{Q_U}(n) = D_{B_U}(n)
\]
as equality of the original scheme Zariski opens.
4. Construct \`complexFibreOriginalSymmetricRestrictedQuotientNormMap\` on the actual open subschemes and prove its commuting and \`IsPullback\` squares. Consequently the claimed finite quotient basic-open restriction really is the *same* original geometric source as the iteration-30 invariant-localized section ring.

**Important:** The cartesian square is only a source-level proof candidate (U). The module does not construct an intrinsic \`Spec S[n^{-1}]\` model for the **target open** or prove the quotient sheaf glues between DIFFERENT original curve affine opens.

### Remaining gaps after iteration 31

| ID | First missing original mathematical producer | State |
|---|---|---|
| G-0 | Kernel/elaboration/API/axiom receipts for all iteration 9–31 source and original finite-flat D | **U, no compilation** |
| S1c,S1d | True original affine B_U/W_U and finite q_U, original scheme swap | U source 17–20 |
| S2a | Actual nested original invariant-ring restrictions and triple identity/cocycle | U source 21–22 |
| S2b geometry | Original arbitrary affine pair overlap and true product restriction | U source 23 |
| S2b-A | General involutive fixed-ring localization | U source 24 |
| S2b-B | Original norm principal opens, finite-orbit prime avoidance, invariant-principal open cover | U source 25–27 |
| S2b-C1–C2 | Restricted original scheme and ℂ-algebra involution, actual sheaf-localized invariant ring equivalence | U source 28–30 |
| **S2b-C3 cartesian** | Original q_U^{-1}D_{Q_U}(n)=D_{B_U}(n), explicit restricted scheme map and true cartesian square | **U source added iteration 31** |
| **S2b-C3 target** | **Identify the actual target-open scheme D_{Q_U}(n).toScheme with \`Spec (Localization.Away n)\`, canonically and with the true quotient inclusion map; compare this identification with iteration 30's fixed-localized sheaf ring** | **M — next first missing leaf** |
| S2b-D | Original invariant quotient restriction on arbitrary W_U∩W_V and correct triple coherence, gluing quotient structure sheaves | M |
| S2c | Produce genuine global separated Sym²(X_C), quotient universality and diagonal ramification | M |
| S3,S4 | Descend actual finite-flat original double D and Cartier line/ideal to the symmetric square, prove universal effective divisor | M |
| I1–I3 | True original two-order determinant insertion, sheaf/Čech/S6 H⁰/H¹, connecting maps, signs, arithmetic norms | M |
| M1–M4 | Global smooth original Green O(p), canonical Bergman/Hodge area, theta/metric descent | M |
| R1–R4 | Horizontal/vertical/infinite/principal original arithmetic RR | M |
| V1,H1 | Original Haar/effectiveness/height/intersection/Hodge positivity | M |
| N1,N2 | Same original global Mumford/Noether, elliptic η/δ/Quillen | M |
| Z1–Z4 | Actual divisor↔H⁰/unit lattice, Green class zeta pole, covers | M |
| D1–D3 | Faltings 2021 semistable plumbing family, moving Green/period/δ | M |

**Next bisection:** the target \`Q_U=Spec S_U\` is an actual affine scheme, so pinned \`IsAffineOpen.isoSpec\`, \`isLocalization_away_of_isAffine\` and \`Spec (Localization.Away n)\` can identify its basic open intrinsically. Keep normalization of that identification, the actual target inclusion, and the origin of the original localized invariant ring explicit. Do NOT infer the global quotient or descent of universal D from this local cartesian calculation.

**Acceptance:** code and ledger committed directly to existing Faltings branch. NO Lean/Lake/CI or axiom checks.


## Iteration 32 — normalize the ACTUAL quotient norm basic open as Spec of the fixed-ring localization (U)

**Starting HEAD:** \`bbb47b008b1765e4299fd1304bae8ffbbfef3263\`.
**Source commit:** \`b63827e040bcc5c3ea293cd0c7fdd51372ab5c7c\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientAwayNormalization.lean\`.

### Bisection result and concrete amendment

Iteration 31 obtained the genuinely original cartesian square q_U⁻¹D_S(n)=D_{B_U}(n). The first missing next producer was not a new abstract quotient but the EXACT NORMALIZATION of the target principal open over \`Spec S\`, S=A_U^{τ_U}, n=aτ_U(a). The pinned Mathlib version already supplies \`basicOpenIsoSpecAway n\` in \`AlgebraicGeometry.Restrict\`, a scheme isomorphism
\[
 \operatorname{Spec}(S)|_{D_S(n)}\;\xrightarrow{\sim}\;
 \operatorname{Spec}(\operatorname{Localization.Away}(n:S)).
\]

The new source specializes this isomorphism to the true original involution-fixed coordinate subalgebra S and proves the crucial *actual morphism over the original quotient target*:
\[
  \bigl(\mathrm{basicOpenIsoSpecAway}(n)\bigr)_{\rm hom}
  \,\circ\,\operatorname{Spec}\bigl(S\to S[1/n]\bigr)
   \;=\; D_S(n).\iota.
\]
The last equality is sourced from the pinned \`IsOpenImmersion.isoOfRangeEq_hom_fac\`; it does not merely assert that the two morphisms have the same set-theoretic image. This allows the new true original source map
\[
   D_{B_U}(n).toScheme
     \to \operatorname{Spec}(S[1/n])
\]
to be formed by composing iteration 31's *actual* restricted quotient map with the target basic-open scheme iso, and its map to \`Spec S\` is proved equal to the restriction of the ORIGINAL \`q_U:B_U→Spec S\`.

This is the target-normalization leaf of S2b-C3 **U source-closed**. The construction reuses pinned Mathlib rather than creating synthetic affine polynomial coordinates or a second unrelated localization.

### Remaining gaps after iteration 32

| ID | First unresolved producer | State |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom receipts for all iterations 9–32 and inherited original finite-flat D | U; no build |
| S1c/S1d | Original affine common-neighborhood/product atlas and finite local q_U | U 17–20 |
| S2a/S2b geom | True nested invariant restriction/cocycles, original affine pair intersections | U 21–23 |
| S2b A–C2 | Fixed localization, stable norm open, finite orbit avoidance, exact original Γ(O) invariant localization | U 24–30 |
| S2b-C3 cartesian | Actual original q_U⁻¹D_S(n)=D_{B_U}(n), restricted scheme cartesian square | U 31 |
| **S2b-C3 normalized target** | Same original D_S(n) is canonically \`Spec(Localization.Away n)\` with its EXACT map to Spec S; original restricted quotient maps to it | **U iteration 32** |
| **S2b-C4 comparison** | **Identify the ring map of the new normalized original quotient restriction with the actual invariant sheaf-localization \`(A_U^τ)[n^{-1}]≅Γ(D_{B_U}(n))^{τ}\` from iteration 30, with the correct direction, identities and commutative ring-map square** | **M — next first missing leaf** |
| S2b-D | On overlapping original U,V, identify quotient-open restrictions over W_U∩W_V, prove mixed-chart cocycle and effective sheaf gluing | M |
| S2c | Produce separated actual global symmetric-square scheme, quotient coequalizer/universality, branch diagonal normalization | M |
| S3,S4 | Descend the original finite-flat double and its Cartier line/ideal, prove universal degree-two divisor | M |
| I1–I3 | Original sheaf/Cech/S6 insertion H⁰/H¹, exact squares, connecting maps, determinant sign/norm | M |
| M1–M4 | Smooth global original Green metric, normalized Bergman/Hodge area and theta/insertion comparison | M |
| R1–R4 | True original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1,H1 | Haar/height/vertical intersection/Hodge/effectivity endpoints | M |
| N1,N2 | Original global Mumford/Noether and elliptic η/δ/Quillen comparison | M |
| Z1–Z4 | Genuine divisor/H⁰/unit lattice, Green class zeta/pole/cover geometry | M |
| D1–D3 | 2021 actual semistable plumbing, moving Green, period and δ asymptotics | M |

**Next iteration:** prove agreement of the local quotient ring-map \`S[1/n]→Γ(D_{B_U}(n))\` induced by the actual scheme morphism with the invariant algebra map from iteration 30. The open-normalization map, the restricted original q_U and \`IsLocalization.algEquiv\` all have **specific choices and orientations**; one must prove they are the same. Do not equate them merely because both are canonical in prose.

**Acceptance:** existing Faltings branch only; no Lean/Lake/CI, kernel or axiom validation. Neither the global quotient nor Faltings 1984/2021 endpoints has been certified.


## Iteration 33 — actual localized quotient ring map agrees with original invariant coefficients (U)

**Starting HEAD:** \`9a7287065d3b0e692c5f4f893d58e0c1b33c4b19\`.
**Source commit:** \`5c690d89f478cde97d376a549664dcda78fc6008\`.
**New source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNormalizedRingMap.lean\`.

### First-half bisection of the source/sheaf normalization equality

After iteration 32, two independent maps from the same ACTUAL original localized invariant ring to the ACTUAL original localized section ring had to be identified:
- the ring hom induced from the real geometry \`g:O=D_{B_U}(n).toScheme→Spec(S[1/n])\`, where \`g\` is built via the true q_U pullback square and pinned \`basicOpenIsoSpecAway\`;
- the ring hom from the true original invariant sheaf comparison \`S[1/n]≅Γ(O,\mathcal O_O)^{τ_O}\` of iteration 30, followed by the inclusion into \`Γ(O,\mathcal O_O)\`.

The first missing *leaf* is the equality of these maps **on S itself**, before applying localization uniqueness. This iteration constructs the real geometric \`S[1/n]→Γ(O,\mathcal O_O)\` from the actual \`ΓSpecIso\` inverse and \`g.appTop\` and proves its precise S-coefficient normalization.

1. The actual original finite quotient q_U is \`B_U.isoSpec.hom≫Spec.map(S↪A_U)\`. Pinned \`Scheme.ΓSpecIso_inv_naturality\` and \`Scheme.toSpecΓ_appTop\` prove that its induced map on sections from S is *literally* the original invariant subalgebra inclusion \`S↪A_U\`.
2. Iteration 32 already proves \`g≫Spec.map(S→S[1/n])=O.ι≫q_U\` as an **equality of schemes**. Applying the true \`appTop\` on sheaves and \`ΓSpecIso_inv_naturality\` gives, for every original invariant section \`s∈S\`,
\[
  g_{\Gamma}\bigl(s/1\bigr)=(O.\iota)^*(s)\in\Gamma(O,\mathcal O_O),
\]
where \`g_Γ\` is the ring map from the SAME original \`g\`.
3. The source creates \`complexFibreOriginalSymmetricNormAwayActualRingMap\` and the elementwise \`..._onInvariant\` statement, maintaining these exact objects and maps without substituting a synthetic fixed-ring model.

**Still missing:** full equality of the two **localization ring homomorphisms**. The correct next step is pinned \`IsLocalization.ringHom_ext (Submonoid.powers n)\`, using this iteration's equality on S and the fact that the iteration-30 \`AlgEquiv\` is an S-algebra equivalence. That final comparison is a separate leaf, not inferred from the above coefficient calculation.

### Remaining gaps after iteration 33

| ID | Exact first unresolved producer | State |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom verification for sources 9–33, especially dependent fixed localization and ΓSpec naturality | U, uncompiled |
| S1c,S1d | Original affine common-neighborhood scheme product and true finite local q_U | U 17–20 |
| S2a | Nested original invariant ring restrictions and triple cocycle | U 21–22 |
| S2b geometry | Affine arbitrary original overlaps with genuine product-chart identification | U 23 |
| S2b-A–C2 | Fixed localization, invariant orbit basic-cover, restricted original swap, local Γ fixed-ring comparison | U 24–30 |
| S2b-C3 | Actual original quotient norm-open pullback and normalized \`D_S(n)≅Spec S[1/n]\` with true morphism | U 31–32 |
| **S2b-C4 coefficient** | Equality of the ACTUAL geometry-induced map \`S[1/n]→Γ(O)\` with original sheaf restriction on every \`s∈S\` | **U iteration 33** |
| **S2b-C4 full map** | **Prove \`g_Γ = inclusion ∘ originalFixedLocalizationEquiv\` on all of \`S[1/n]\`, using actual source S coefficient agreement and localization uniqueness** | **M — next first leaf** |
| S2b-D | Original quotient sheaf descent on arbitrary W_U∩W_V, localization/refinement compatibility and triple cocycles | M |
| S2c | Global separated \`Sym² X_C\`, genuine geometric quotient and diagonal branch normalization | M |
| S3,S4 | Descend true original finite-flat D and Cartier ideal, prove universal effective degree-two family | M |
| I1–I3 | Original determinant insertion: genuine sheaf/Cech/S6 H⁰/H¹, connecting maps, signs and arithmetic metric | M |
| M1–M4 | Global original smooth Green O(p), Bergman/Hodge area, theta/insertion isometry | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1,H1 | Original Haar and height/Hodge/vertical intersection/positivity endpoints | M |
| N1,N2 | Original same-section global Mumford/Noether, elliptic δ/eta/Quillen | M |
| Z1–Z4 | Actual divisor↔H⁰/unit lattice, Green zeta pole and cover geometry | M |
| D1–D3 | Faltings 2021 semistable original plumbing, moving Green/period/δ | M |

**Next iteration 34:** build the literal composite \`S[1/n]→Γ(O)^{τ_O}→Γ(O)\` using iteration 30's \`AlgEquiv\`, prove its value on \`s/1\` by \`AlgEquiv.commutes\`, and finish equality with \`g_Γ\` using the pinned \`IsLocalization.ringHom_ext\`. Then proceed to original U,V quotient overlap gluing.

**Acceptance:** all source committed to existing Faltings branch, no Lean/Lake/CI/kernel/axiom proof acceptance.


## Iteration 34 — full agreement of actual geometric quotient localization with original sheaf fixed-localization (U)

**Starting HEAD:** \`1ee135c82160a88207df500bb56f431ce4678c0c\`.
**Source commit:** \`f32dab5ba618409e12c3324f4114249feb90e98f\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNormalizedLocalizationAgreement.lean\`.

### Backward bisection and source amendment

The first remaining S2b-C4 leaf was equality of TWO actually constructed maps from the same original invariant localization to the same actual original regular-section ring:
\[
 \underbrace{\phi_{\mathrm{geom}}}_{\substack{\text{actual original scheme}\\
            g:D_{B_U}(n)\to\operatorname{Spec}S[1/n]}}
 :
 S[1/n]\to L=\Gamma(D_{B_U}(n),\mathcal O),
\]
versus
\[
 \underbrace{\phi_{\mathrm{fixed}}}_{\substack{\text{actual sheaf localization}\\
             S[1/n]\xrightarrow{\sim}L^{\tau_O}\hookrightarrow L}}
 :
 S[1/n]\to L.
\]
Both had been named and derived, but claiming they coincide simply because they are "canonical" would leave a material map-level mathematical hole.

**Iteration 34 produces this equality at the real ring-homomorphism level.** The new source:
1. Forms \`complexFibreOriginalSymmetricNormAwayFixedSheafRingMap\` as the ACTUAL original section fixed-subalgebra inclusion following the iteration-30 S-algebra equivalence, retaining the real original \`O.ι.appTop\` restriction and local scheme swap \`τ_O\`.
2. Proves \`...FixedSheafRingMap_onInvariant\` from the literal \`AlgEquiv.commutes\` and the exact original equivariant sheaf map: \`φ_fixed(s/1) = O.ι.appTop(s)\`, for every \`s∈S\`.
3. The previous iteration 33 already proved the *same* equality for \`φ_geom\`, using actual \`q_U\` sheaf coefficients and the normalized scheme map from iteration 32.
4. Apply pinned \`IsLocalization.ringHom_ext (Submonoid.powers n)\` to these two original ring homomorphisms; the equality on S yields
\[
   \phi_{\mathrm{geom}}=\phi_{\mathrm{fixed}}
      : S[1/n]\longrightarrow \Gamma(D_{B_U}(n),\mathcal O).
\]
This is a **full ring-map normalization statement**, not only an isomorphism of abstract source and target rings. The genuine original geometric morphism and local invariant-sheaf equivalence are thereby compared at the same source objects.

The equality is **U source-only** until Lean compilation/kernel checks. The next mathematical work is DIFFERENT original affine U,V chart overlap descent; equality within each U's localized principal subchart does not imply the global quotient can be glued without further overlap maps/cocycles.

### Remaining gaps after iteration 34

| ID | Exact remaining original producer | State |
|---|---|---|
| G-0 | Lean elaboration, kernel and axiom receipts for iterations 9–34 (especially dependent ΓSpec naturality/localization) plus original finite-flat double D | U, not compiled |
| S1c/S1d | Genuine original W_U≅U×U cover, finite local q_U and original scheme swap | U 17–20 |
| S2a/S2b geometry | Real original nested invariant ring restrictions/triple cocycle and affine pair intersections | U 21–23 |
| S2b-A–C2 | Genuine equivariant localization, orbit-norm basic covers, original local swap/sheaf invariant comparison | U 24–30 |
| S2b-C3 | Cartesian q_U norm-principal square and exact target Spec-localization normalization | U 31–32 |
| S2b-C4 base | Equality of actual localized geometric coefficient map with real original restriction on all S | U 33 |
| **S2b-C4 full normalization** | Actual localized original q_U geometric ring map equals inclusion of iteration-30 genuine fixed sheaf localization for every element of S[1/n] | **U source added iteration 34** |
| **S2b-D1** | **For arbitrary original U,V, with T=U∩V affine, prove the two original quotient chart target restrictions \`Q_T→Q_U\`, \`Q_T→Q_V\` are the actual scheme maps dual to the nested original invariant-ring restrictions; establish commuting squares with \`B_T→B_U,B_V\`** | **M — first next mathematical leaf** |
| S2b-D2 | Prove that these quotient target transition morphisms are open immersions with correct ranges on actual mixed overlap orbits, via the invariant-principal cover/localization and finite-orbit avoidance | M |
| S2b-D3 | Prove triple quotient-overlap cocycles and effective gluing of the actual original fixed-ring structure sheaves | M |
| S2c | Construct global separated original Sym²(X_C), geometric/categorical quotient and diagonal ramification | M |
| S3,S4 | Descend actual original finite-flat universal D and Cartier ideal, prove universal effective degree-two divisor | M |
| I1–I3 | Original two-stage exact sheaf/Čech/S6 H0/H1 determinant/sign/norm diagrams | M |
| M1–M4 | Global original smooth Green metric, canonical Bergman area and theta/insertion comparison | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1,H1 | Original Haar/effectiveness/Hodge-height/component intersections/positivity | M |
| N1,N2 | Original global Mumford/Noether and elliptic η/δ/Quillen normalizations | M |
| Z1–Z4 | Real original divisor/H0-unit lattice class pole and covering geometry | M |
| D1–D3 | Original 2021 genuine semistable plumbing family and uniform moving Green/period/δ | M |

**Next bisection:** transport the nested original affine curve scheme map \`B_T→B_U\` to the actual quotient chart schemes using the *already proved* \`ρ_{TU}:S_U→S_T\` and pinned \`Spec.map\`. Prove that this quotient transition commutes with BOTH real source maps \`q_U,q_T\` as scheme morphisms, not merely at the level of coordinate ring equations. Only then investigate whether the transition \`Q_T→Q_U\` is an OPEN IMMERSION and supports effective quotient gluing.

**Acceptance:** source directly committed to existing Faltings branch; no Lean/Lake/CI/kernel validation; all global 1984/2021 endpoints remain open.


## Iteration 35 — genuine original nested quotient target transitions and scheme squares (U)

**Starting HEAD:** \`24bd0ad70966aeffbf8463432ec1726d8c86222f\`.
**Source commit:** \`913cb30083adf7cb0ab59117eaa419cdafe82778\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientTransition.lean\`.

### Backward bisection and concrete amendment

The first remaining S2b-D1 producer is the *scheme-level* compatibility between original nested product charts B_U⊂B_V and their actual invariant quotient targets Q_U=Spec S_U, Q_V=Spec S_V, where S_U=Γ(B_U)^τ_U and S_V=Γ(B_V)^τ_V. The preceding source had actual ring maps \`ρ_{UV}:S_V→S_U\` and their cocycles, but not the corresponding **geometric quotient transition**.

The new source:
1. Defines the ORIGINAL target scheme map \`t_{UV}:Q_U→Q_V\` from pinned \`Spec.map(ρ_{UV})\`, without postulating an abstract quotient transition.
2. Proves the exact ring map equality
\[
   \rho_{UV}\circ(S_U\hookrightarrow A_U)
   \quad\text{as categorical composition}\quad
   S_V\longrightarrow S_U\longrightarrow A_U
   \;=\;
   S_V\hookrightarrow A_V\longrightarrow A_U,
\]
using the already constructed actual \`B_U→B_V\` structure-sheaf restriction and the true fixed-subalgebra map.
3. Uses pinned \`Scheme.isoSpec_hom_naturality\` to upgrade that coefficient square to the literal **ORIGINAL SCHEME-morphism equation**
\[
  r_{UV}\circ q_V=q_U\circ t_{UV}
\]
in arrow-order notation \`r_UV≫q_V=q_U≫t_UV\`. Both q_U and q_V are the SAME actual finite quotient chart maps built in iteration 20, and r_UV is the SAME original product-chart restriction from iteration 21.
4. Records the strict scheme-level triple transition \`t_{UV}≫t_{VW}=t_{UW}\`, induced from iteration-22 fixed-ring restriction cocycles, without choosing new overlap scalar data.

This fills S2b-D1 **at U source level**. It does NOT prove \`t_{UV}\` is an open immersion, that its image is the quotient of a prescribed invariant open, or that these local Q_U glue into a separated scheme. Those are the mathematical frontier; a mere affine Spec ring map must not be counted as open immersion without proof.

### Remaining gaps after iteration 35

| ID | Exact first missing original mathematical producer | State |
|---|---|---|
| G-0 | Lean/kernel/axiom certification of iterations 9–35 and upstream original finite-flat D | U; not compiled |
| S1c/S1d | Original common-affine B_U/W_U atlas and actual local finite q_U | U 17–20 |
| S2a, S2b geometry | Original nested ring restriction and strict cocycle; affine arbitrary U,V intersection | U 21–23 |
| S2b A–C2 | Actual fixed localization, invariant norm principal cover, restricted true local sheaf involution and fixed-localization equivalence | U 24–30 |
| S2b-C3 | True cartesian basic-open original q_U restriction, target canonical \`D_S(n)≅Spec S[1/n]\` | U 31–32 |
| S2b-C4 | Equality of the ACTUAL geometric original local quotient ring map with the original sheaf fixed-localization map, on all localized elements | U 33–34 |
| **S2b-D1** | Actual nested original quotient target maps \`t_{UV}:Q_U→Q_V\`, exact commuting q/r/t square and true triple cocycles | **U iteration 35** |
| **S2b-D2 openness** | **Prove the true \`t_{UV}\` is an open immersion with image the quotient of the actual original B_U⊂B_V, using the invariant-principal cover and pinned localization; prove its true quotient basic-open restriction and base-change properties.** | **M — first next leaf** |
| S2b-D3 | Compare the two actual quotient target restrictions on every U∩V, construct compatible overlap isomorphisms and triple cocycles, then effective gluing | M |
| S2c | Actual separated original \`Sym²(X_C)\` and geometric/categorical quotient property with correct diagonal ramification | M |
| S3,S4 | Descend the original finite-flat D and Cartier ideal and universal effective degree-two divisor | M |
| I1–I3 | True original sheaf/Čech/S6 H0/H1 insertion and determinant sign/norm coherence | M |
| M1–M4 | Global original smooth O(p) Green metric, canonical Bergman/Hodge measure, theta/insertion descent | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1,H1 | Original Haar/effectiveness, Hodge/height/intersection positivity | M |
| N1,N2 | Original Mumford/Noether and elliptic η/δ/Quillen comparison | M |
| Z1–Z4 | Actual divisor↔H0/unit, Green class zeta pole and covering geometry | M |
| D1–D3 | True original Faltings 2021 semistable plumbing and moving Green/period/δ | M |

**Next bisection:** For the fixed-ring map \`ρ_{UV}:S_V→S_U\`, prove *locally on Q_V* that the image of \`Q_U\` is a union of genuine invariant-principal basic opens, and on each such open \`ρ_{UV}\` becomes an isomorphism of the appropriately localized source/target coordinate rings. Only then invoke the Mathlib local-to-global open-immersion criterion. In particular, use the genuine original swap-stable open W_U⊂B_V and actual invariant-principal finite-orbit avoidance, not a guessed single global denominator.

**Acceptance:** existing branch, new source and separate gap list committed; no Lean/Lake/CI, kernel or axiom receipt; no paper-level Faltings completion claim.


## Iteration 36 — actual original nested B_U→B_V is an open immersion with exact pair-locus image (U)

**Starting HEAD:** \`c48c8c7282e2180a7fe043e85a328769aefafe36\`.
**Source commit:** \`5547d8c9008af2b7747e305f6aec12bb8d6d953d\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedChartOpen.lean\`.

### Backward bisection and source-level amendment

Iteration 35 supplies the genuine quotient target transition \`t_UV:Q_U→Q_V\` and its original q/r/t square. Before proving that \`t_UV\` is an open immersion, the real *source* inclusion \`r_UV:B_U→B_V\` must itself be shown to be an actual open immersion with known image. That does **not** follow merely from two equations of the relative curve projections unless it is attached to the original scheme open atlas.

For true original affine curve opens U⊆V, iteration 36:
1. Proves the ACTUAL original scheme equation
\[
 r_{UV}\gg j_V=j_U:\quad B_U\to B=X_{\mathbf C}\times_{\mathbf C} X_{\mathbf C},
\]
where \`j_U,j_V\` are the existing original product-chart open immersions. The equality is checked on BOTH real original B projections, using the preexisting exact \`homOfLE≫V.ι=U.ι\`.
2. Invokes pinned \`IsOpenImmersion.of_comp\` on \`r_{UV}\gg j_V=j_U\` to deduce **actual open immersion** of the original nested pair charts (not an assumed geometric frame/regularity hypothesis).
3. Proves its exact underlying image:
\[
 \operatorname{range}(r_{UV}) =
       j_V^{-1}(W_U)\ \subset B_V,
\quad W_U=\operatorname{pr}_1^{-1}(U)\cap\operatorname{pr}_2^{-1}(U).
\]
The reverse inclusion uses the previously constructed scheme-level equality \`range(j_U)=W_U\` and injectivity of the true open immersion \`j_V\`. It therefore includes arbitrary scheme points, not only complex-rational points.

This completes the S2b-D2 *original source openness* prerequisite at U source level. It does **not** prove the induced quotient transition \`t_UV\` is open, because taking invariants of a general scheme-open restriction requires the true invariant principal refinements and their structure sheaf maps.

### Remaining gaps after iteration 36

| ID | Exact next mathematical producer | State |
|---|---|---|
| G-0 | Lean/kernel/API/axiom certification of iteration 9–36 code and original double finite flatness | U, not compiled |
| S1c/S1d | Original W_U≅B_U affine atlas and local finite quotient q_U | U 17–20 |
| S2a/S2b geometry | Original nested algebra restriction/cocycles and true affine overlap geometry | U 21–23 |
| S2b-A–C2 | Actual invariant localization, orbit-norm covers and true localized fixed-sheaf comparison | U 24–30 |
| S2b-C3,C4 | Original cartesian quotient norm-open, target Spec localization and full normalized ring-map comparison | U 31–34 |
| S2b-D1 | Original quotient target transitions \`t_UV\`, q/r/t squares and triples | U 35 |
| **S2b-D2 source openness** | Original \`r_UV:B_U→B_V\` is open immersion with exact image \`j_V⁻¹W_U\` | **U iteration 36** |
| **S2b-D2 quotient openness** | **Use the actual invariant-principal cover of \`range(r_UV)\` and the original normalized quotient localization comparison to prove \`t_UV:Q_U→Q_V\` is a genuine OPEN IMMERSION with correct image, and its local restrictions are isomorphisms** | **M — first next leaf** |
| S2b-D3 | Build original U,V quotient overlap isomorphisms and triple cocycles; glue schemes + invariant structure sheaves | M |
| S2c | Global separated \`Sym² X_C\`, actual quotient/coequalizer property and original diagonal ramification | M |
| S3,S4 | Descend true original finite-flat universal double, its Cartier ideal and universal effective divisor | M |
| I1–I3 | True original two-order insertion/Čech/S6 H⁰/H¹, connecting maps, signs and arithmetic determinant metric | M |
| M1–M4 | Global original smooth Green O(p), canonical area and theta/Picard isometry | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1,H1 | Genuine Haar/effectiveness, height/Hodge/intersection positivity | M |
| N1,N2 | Original global Mumford/Noether, elliptic η/δ/Quillen | M |
| Z1–Z4 | Actual divisor↔H⁰/unit, Green lattice class pole and cover geometry | M |
| D1–D3 | Faltings 2021 semistable plumbing and moving Green/period/δ | M |

**Next bisection:** for each actual point of original nested source B_U, choose an invariant norm-basic open of B_V whose entire scheme open lies inside \`range(r_UV)\` using the iteration-27 finite-orbit construction. Use iteration-31 q-basic-open cartesian square and iteration-34 full ring-map normalization to compare the open restriction \`Q_U\` above that norm-open with \`Q_V\)'s actual principal basic open. Prove these restrictions are **isomorphisms of schemes** before invoking any local-global open-immersion criterion.

**Acceptance:** changes on original existing branch only, no Lean/Lake/CI or kernel certificate; neither global Sym² nor Faltings paper endpoints is marked complete.


## Iteration 37 — actual orbit-norm and source/quotient basic-open naturality under nested original charts (U)

**Starting HEAD:** \`a0d39833a1525fb48e5ced8ec07eab7b802d1c0b\`.
**Code commit:** \`3a93411e8d41d1cc4f3456a34738f6678a6b6ca5\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedNormNaturality.lean\`.

### Backward bisection and source amendment

S2b-D2 needs a genuine local proof of openness for t_UV:Q_U→Q_V, not an unsupported assertion that a map of invariant Spec rings is automatically an open immersion. The missing first DENOMINATOR-LEVEL leaf is **norm compatibility under the real original chart restriction**. For actual affine curve opens U⊆V, an original genuine section v∈A_V=Γ(B_V,O), let v_U=r_UV^*v∈A_U. The source proves:
\[
 \rho_{UV}\bigl(v\,\tau_V^*(v)\bigr)
   =v_U\,\tau_U^*(v_U)
   \quad\text{IN THE ACTUAL fixed ring }S_U=A_U^{\tau_U}.
\]
The proof uses the earlier ACTUAL original equivariant regular-section map and \`map_mul\` and checks equality in the true fixed *subalgebra*, not merely the underlying reduced curve points.

It then attaches the exact same original denominator to BOTH genuine source and quotient target transition schemes:
\[
 \begin{aligned}
 r_{UV}^{-1}D_{B_V}(N_{\tau_V}v)
    &=D_{B_U}(N_{\tau_U}v_U),\\
 t_{UV}^{-1}D_{Q_V}(N_{\tau_V}v)
    &=D_{Q_U}(N_{\tau_U}v_U).
 \end{aligned}
\]
These are equality of ORIGINAL ZARISKI scheme-opens, by pinned \`Scheme.preimage_basicOpen_top\` and \`SpecMap_preimage_basicOpen\`. They contain nilpotent-sheaf and nonclosed-point information because the equalities are defined on true schemes.

This gives the exact local domain/codomain data required to form restricted transition maps, compare them with the normalized quotient norm-open maps of iterations 31–34, and prove an actual local isomorphism before any global openness claim. **The local isomorphism is still NOT proved in this iteration**.

### Remaining gaps after iteration 37

| ID | First absent original mathematical producer | State |
|---|---|---|
| G-0 | Lean/kernel/API/axiom audit of iteration 9–37 source and original double finite-flat geometry | U, no compilation |
| S1c/S1d | Original affine B_U atlas, actual finite local q_U with true swap | U 17–20 |
| S2a/S2b geometric | Real nested section restriction and cocycle, affine arbitrary curve intersections | U 21–23 |
| S2b-A–C2 | Actual fixed localization, invariant-principal norm covers, restricted original scheme/sheaf equivariance | U 24–30 |
| S2b-C3/C4 | Cartesian actual quotient norm-open, Spec localization normalization, full original geometric/sheaf map agreement | U 31–34 |
| S2b-D1 | Actual nested quotient target t_UV and scheme-level q/r/t square, triple cocycle | U 35 |
| S2b-D2 source | Actual original nested B_U→B_V open immersion and exact image in original product atlas | U 36 |
| **S2b-D2 norm naturality** | Genuine \`ρ_UV(NτV v)=NτU(r_UV^*v)\` in actual invariant rings and matching source/target Zariski principal-open preimages | **U source iteration 37** |
| **S2b-D2 local isomorphism** | **For a genuine invariant norm-basic open D(n)⊆image(r_UV), identify its original source restriction with B_V|D(n), prove the induced localized fixed-ring map is an isomorphism and derive the actual restricted t_UV quotient chart map is a scheme isomorphism** | **M — first next leaf** |
| S2b-D2 global openness | Derive t_UV is an open immersion with precisely the quotient-open image of original B_U via invariant-principal open cover and local-to-global criterion | M |
| S2b-D3 | Mixed U,V quotient overlap isomorphisms, strict triple cocycles and actual scheme/sheaf gluing | M |
| S2c | Produce separated global original Sym² and quotient/coequalizer property including diagonal ramification | M |
| S3/S4 | Original genuine finite-flat universal D, Cartier ideal and universal effective divisor descent | M |
| I1–I3 | Original two-order sheaf/Čech/S6 H0/H1 insertions, determinants/signs/norms | M |
| M1–M4 | Global smooth original Green O(p), normalized Bergman/Hodge area and theta/insertion | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1/H1 | Original Haar, Hodge/height, intersection and positivity | M |
| N1,N2 | Original global Mumford/Noether, elliptic η/δ/Quillen constants | M |
| Z1–Z4 | Original divisor↔H0/unit, Green class zeta pole/cover geometry | M |
| D1–D3 | 2021 semistable plumbing, moving Green/period/δ | M |

**Next bisection:** Form the real restricted source map \`B_U|D(r^*n)→B_V|D(n)\` and target map \`Q_U|D(ρn)→Q_V|D(n)\` via pinned open pullback maps, and prove the two localized q maps commute with these restrictions. Then establish **local isomorphism** under the *actual* containment D(n)⊆image(r_UV), using localization uniqueness and the original actual source-open isomorphism. Do not mark the quotient transition open until this is done.

**Acceptance:** committed U source to original existing Faltings branch; no Lean/Lake/CI or proof/axiom certification.


## Iteration 38 — actual restricted original nested source and quotient norm-square maps (U)

**Starting HEAD:** \`0a2c93538afc58b6ec140abcdf4a769a3b5539ce\`.
**Code commit:** \`bb35a0c143dde5cea1b6aefdfb9e484e3ac06252\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedNormSquares.lean\`.

### Bisection and concrete source amendment

At iteration 37, both original r_UV and quotient t_UV had true Zariski norm-principal inverse image equations, but these **did not themselves construct morphisms of their restricted open subschemes** or a localized commuting quotient square. Iteration 38 fills precisely this missing scheme-level bridge.

For actual U⊆V original affine curve opens, v∈Γ(B_V), v_U=r_UV^*v and n_V=vτ_V(v), n_U=v_Uτ_U(v_U):
1. Use the pinned \`IsOpenImmersion.lift\` through the generic original \`originalSchemePullbackOpenMap\`, with iteration-37 literal source open equality, to construct the ACTUAL original scheme map
\[
 r_n:D_{B_U}(n_U).toScheme\longrightarrow D_{B_V}(n_V).toScheme.
\]
2. The same construction, using the iteration-37 TRUE invariant quotient target open equality, gives the actual target map
\[
 t_n:D_{Q_U}(n_U).toScheme\longrightarrow D_{Q_V}(n_V).toScheme.
\]
3. The source \`r_n\` is shown to remain an **open immersion**, using the actual \`r_UV\` open immersion, its basic-open source restriction and pinned \`IsOpenImmersion.of_comp\`.
4. Finally, use the original q/r/t scheme square from iteration 35, the original basic-open quotient map factorization from iteration 31, and both literal scheme-open lift equations to prove the fully restricted original commuting square
\[
  r_n\gg(q_V|D_{B_V}(n_V))
   = (q_U|D_{B_U}(n_U))\gg t_n
\]
**as equality of scheme morphisms**. The proof cancels the genuine open immersion \`D_{Q_V}(n_V).ι\`, so it is stronger than comparison on reduced points or an equality of K₀ classes.

This is an original map/overlap *normalization* bridge only. It is still source U, no compilation. It does **not** prove the target t_n is a scheme isomorphism, nor that the full t_UV is an open immersion. The latter needs the local invariant restriction/isomorphism argument on norm-principal neighborhoods whose actual open subsets lie inside the range of r_UV.

### Remaining gaps after iteration 38

| ID | Exact first missing original mathematical producer | State |
|---|---|---|
| G-0 | Lean/kernel/API/axiom proof certification for iterations 9–38 and upstream true D finite-flat claims | U; no build |
| S1c/S1d | True original affine B_U cover and finite local q_U | U 17–20 |
| S2a/S2b geometric | Original nested invariant-ring restrictions/cocycles and affine U,V intersections | U 21–23 |
| S2b A–C2 | Actual fixed localization, original stable norm-basic cover and original sheaf fixed-ring comparison | U 24–30 |
| S2b-C3/C4 | Cartesian original q_U norm-open, Spec localization normalization, full localized ring-map equality | U 31–34 |
| S2b-D1 | Original nested quotient transition t_UV and strict q/r/t, triple squares | U 35 |
| S2b-D2 source | Original r_UV open immersion with exact pair-image | U 36 |
| S2b-D2 denominators | Exact actual norm restriction and source/quotient basic-open inverse images | U 37 |
| **S2b-D2 restricted squares** | Actual r_n/t_n restricted norm-open scheme maps, source r_n open immersion and exact restricted q/r/t commuting square | **U iteration 38** |
| **S2b-D2 local iso** | **If a genuine invariant norm-basic source open D_BV(n) lies in range(r_UV), prove the corresponding restricted quotient t_n is an isomorphism, by true localized invariant Γ-ring comparison and original restricted source iso** | **M — next first mathematical leaf** |
| S2b-D2 global open | Prove the full quotient transition t_UV is open immersion with its correct quotient-open image using invariant principal cover and local-to-global | M |
| S2b-D3 | Actual mixed original U,V quotient overlap isomorphisms/triples and effective gluing | M |
| S2c | Global original separated Sym² scheme, quotient universal property, diagonal ramification | M |
| S3/S4 | Descend actual finite-flat original universal D and its Cartier ideal, effective degree-two universal divisor | M |
| I1–I3 | Original two-order sheaf/Cech/S6 H⁰/H¹ insertions, determinant signs/norm coherence | M |
| M1–M4 | Global original smooth Green O(p), Bergman area, theta/insertion metric comparison | M |
| R1–R4 | True original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1/H1 | Original Haar, Hodge/height, component intersection, effectivity positivity | M |
| N1/N2 | Genuine original Mumford/Noether, elliptic η/δ/Quillen | M |
| Z1–Z4 | Original divisor↔H⁰/unit, Green lattice class pole and cover pushforward | M |
| D1–D3 | Faltings 2021 actual semistable/plumbing family and moving Green/period/δ | M |

**Next leaf:** prove the genuine inverse original scheme map \`D_{B_V}(n)→B_U\` from containment \`D_{B_V}(n)⊆range(r_UV)\`, identify its action on section rings with the original \`B_V→B_U\` restriction over the norm principal, and use the already constructed fixed-localization comparison to show \`Q_U|D(ρn)→Q_V|D(n)\` is an actual **scheme iso**. Do not treat source r_n openness or a cartesian square alone as implying target t_n is an isomorphism.

**Acceptance:** new source and updated ledger committed on original Faltings branch, no Lean/Lake/CI or kernel certification.


### Post-iteration-38 source audit and independent first-jet checkpoint

**Snapshot before this audit update:** \`21a8eaa75bda41125b1656bf46782a15b79b3988\`.

1. **This agent's eight new original-symmetric modules, iterations 31–38:** 33 named Lean definitions/theorems (file declaration counts 8, 4, 3, 3, 4, 3, 4, 4 by iteration). Static repository-tree checks confirm all their direct \`RequestProject.*\` imports resolve, no dependency cycle among these eight, no explicit line-level \`sorry\`, \`admit\` or \`axiom\`, balanced \`/- -/\` comment markers, and namespace closures. This is a **text/import scan only**. None of the iteration 31–38 candidate proofs was compiled, elaborated, kernel checked or subjected to \`#print axioms\` by this agent; status stays **U**.
2. **Independently committed first-jet verification:** the repository now also contains \`Verification/FaltingsOriginalFirstJetAudit.lean\` and \`docs/Faltings/FIRST_JET_CHECK_2026-10-13.md\`. The latter reports an unchanged focused Lean 4.28 check for the **separate** \`ComplexFibreOriginalFirstJetSurjection.lean\` producer, plus an audit of four endpoints with axioms \`propext\`, \`Classical.choice\`, and \`Quot.sound\`. This is a repository-supplied report from another workflow, **not a compilation performed or independently reproduced in this iteration**.
3. **Specific first-jet gap update:** on the strength of that separate focused report, the narrow *original affine first-jet value/derivative surjectivity under a Cartier generator* can be tracked as **reported checked**. Do NOT propagate this status to the square-ideal kernel, length-two quotient, ordered universal degree-two family, original two-point insertion coherence, determinant comparison, global Green metric or full arithmetic RR; the report explicitly excludes those downstream proofs. It also does not certify the new symmetric-square source subtree.

**Current first mathematical gap after iteration 38:** demonstrate that an ORIGINAL norm-basic restriction of \`t_{UV}:Q_U→Q_V\` is a scheme **isomorphism** whenever its source open lies in \`range(r_{UV})\`, using actual localized invariant-ring comparisons and the original source-open inverse. Only then prove target open immersion, quotient overlaps/gluing, global Sym², and universal D descent. All the independent DRR/Green/volume/Noether/zeta/2021 gaps remain explicitly open as tabulated in iteration 38.


## Iteration 39 — repository rescan; original nested norm-source isomorphism under image containment (U)

**Starting HEAD:** \`b80e90c765f77e07834d9279739e87063509b9eb\`.
**Source commit:** \`b0cd605771bd3f585d76ea5c246133d025f080ca\`.
**Source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedNormSourceIso.lean\`.

### Rescan before iteration 39

- The original \`codex/faltings-branch\` HEAD remained **unchanged** from the iteration-38 audit when this run began. The direct branch tree had 7,455 entries. Iterations 9–38 are all retained in this ledger; the eight iteration-31–38 source candidates are present but have **no checked Lean acceptance**.
- The branch carries a separate reported **focused Lean-checked** first-jet producer and audit in \`docs/Faltings/FIRST_JET_CHECK_2026-10-13.md\`, with four standard-axiom endpoints. Its checked value/derivative surjectivity does **not** prove length-two square-ideal kernel, universal divisor, determinant insertion or this symmetric quotient construction.
- \`docs/Faltings/REMAINING_WORK_CHECKPOINT_2026-10-12.md\` records other checked original point-fibre/cohomology sources plus inactive unverified Green/metric and RR drafts. These are not equivalent to certified entire Theorem 1/3 or 2021 degeneration.
- The scanned branch heads for \`main\`, \`codex/mumford-branch\`, \`codex/drr-branch\` were respectively \`ebf5dd54\`, \`7baa8c33\`, \`6d42d310\`. Their ongoing independently checked work does not replace the real Faltings original symmetric-square quotient open-immersion leaf; no source was copied/merged from these branches. No Parshin paths were touched.

### Exact bisection and code amendment

The remaining gap S2b-D2 from iteration 38 involves t_UV:Q_U→Q_V, with Q_i=Spec Γ(B_i)^τ and original B_U⊂B_V. First distinguish source from quotient. If an actual original target norm-basic open \`D_{B_V}(n_V)\` lies inside the image of the true source open immersion \`r_{UV}:B_U→B_V\`, the **restricted source** map
\[
 D_{B_U}(r_{UV}^* n_V).toScheme
   \longrightarrow D_{B_V}(n_V).toScheme
\]
is itself an isomorphism, *before taking invariants*. The new module proves a generic form using the actual \`originalSchemePullbackOpenMap\` and literal open-image containment. It shows the original restricted source map is an open immersion and surjective on the entire underlying scheme, hence a scheme isomorphism by the pinned \`isIso_of_isOpenImmersion_of_opensRange_eq_top\`. The same proof specializes to \`complexFibreOriginalSymmetricNestedNormSourceMap_isIso\`. This is U source, not compiler-checked, but does not postulate a source inverse or use only closed points.

### Remaining gaps after iteration 39

| ID | First unresolved original producer | State |
|---|---|---|
| G-0 | Elaborate/kernel-audit new original-symmetric sources 9–39, actual finite-flat D, and check ordinary axioms; retain separate first-jet receipt | U, unchecked |
| S1c/S1d | Original common-affine pair atlas and genuine local finite quotient with actual swap | U 17–20 |
| S2a/S2b geometry | Actual nested invariant restrictions/cocycles and affine arbitrary overlaps | U 21–23 |
| S2b A–C4 | Fixed ring localization, invariant-principal covers, true sheaf metrics/source actions, cartesian quotient norm-square and normalized ring map | U 24–34 |
| S2b-D1 | Genuine nested quotient transitions t_UV and scheme commuting/triple squares | U 35 |
| S2b-D2 | Source open immersion, actual norm preimages, and localized q/r/t commutative square | U 36–38 |
| **S2b-D2 source iso** | Under exact original image containment, prove restricted \`r_n\` is a scheme isomorphism | **U, source candidate iteration 39** |
| **S2b-D2 equivariant sheaf iso** | **Show restricted \`r_n\` intertwines the actual local scheme swaps, hence its actual Γ map is an equivariant \`ℂ\`-algebra equivalence, inducing an equivalence on literal fixed subalgebras.** | **M — first next mathematical leaf** |
| S2b-D2 target iso | Transport that fixed-ring equivalence via the iteration-30/34 original normalized localization to derive \`t_n\` is a genuine scheme isomorphism | M |
| S2b-D2 global open | Establish t_UV open immersion with its exact quotient-open image, using orbit norm-principal cover | M |
| S2b-D3/S2c | Mixed original U,V quotient overlap/triple descent, separated global Sym² and actual quotient, diagonal ramification | M |
| S3,S4 | Descend true original finite-flat degree-two D, Cartier line and universal divisor | M |
| I1–I3 | Original insertion H⁰/H¹/Čech/S6, determinant signs/base change/metrics | M |
| M1–M4 | Smooth global Green O(p), canonical normalized Bergman/Hodge area, theta/metric insertion | M |
| R1–R4 | True original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1,H1 | Original Haar/height/Hodge/intersection/positivity | M |
| N1,N2 | Global Mumford/Noether section and elliptic η/δ/Quillen comparisons (other branches) | M |
| Z1–Z4 | Original divisor/H0-unit and Green zeta/lattice/cover pole | M |
| D1–D3 | Faltings 2021 moving semistable plumbing/Green/period/δ | M |

**Next iteration:** restrict the same real original τ_U and τ_V to both original norm opens. Use the previously proved full-source equivariance r_UV≫τ_V=τ_U≫r_UV and literal norm preimage equality; cancel the target norm-open immersion to prove r_n≫τ_V,n=τ_U,n≫r_n. Under the iteration-39 source iso, induce the exact original Γ-ring equivariant isomorphism, then compare invariant localization. Do not mark the quotient t_n an iso until that comparison is actually produced.

**Acceptance:** directly committed on existing Faltings branch; no Lean/Lake/CI/kernel run; no new branch, no Parshin edits.


## Iteration 40 — exact original restricted scheme-swap equivariance; reconciliation with commit 74942d88 (U)

**Starting branch HEAD for this iteration:** \`929679a1ea0904b3f9f9e0e45a06d7e26ca5835e\`.
**New source commit:** \`e235b854d46cb58d98d59b47d95fe12e5a6929dc\`.
**Source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedNormEquivariance.lean\`.

### Backward bisection and amendment

The iteration-39 map \`r_n:O_U→O_V\` of **the real original source norm-principal subschemes** becomes an isomorphism when the target norm open is contained in the image of the genuine open immersion \`r_{UV}:B_U→B_V\`. To transport that isomorphism into the actual local quotient invariant rings, the ORIGINAL restricted scheme involutions must intertwine *exactly the same map*. Iteration 40:
1. Takes the previously constructed genuine \`r_{UV}≫τ_V=τ_U≫r_{UV}\`, not a freely postulated algebra action.
2. Uses the true original norm-open restrictions \`O_U.ι, O_V.ι\`, the *same* restricted \`r_n\`, and actual local scheme swaps \`τ_{U,n},τ_{V,n}\`.
3. Cancels the true open-immersion \`O_V.ι\` to prove the full scheme-morphism equality
\[
       r_n\gg\tau_{V,n}=\tau_{U,n}\gg r_n.
\]
4. Applies the original \`Scheme.Hom.comp_appTop\` to derive the literal contravariant structure-sheaf equivariance
\[
       r_n^*(\tau_{V,n}^*s)=\tau_{U,n}^*(r_n^*s)
\]
for **every** original regular section \`s∈Γ(O_V,⊤)\`, including nilpotent terms.

This is source-level closure of the next **equivariance** predecessor, NOT proof of the target quotient isomorphism. No Lean/Lake/CI was run for this new source.

### Direct check of separately pushed Faltings commit 74942d88

The exact commit \`74942d884a05d49369f0a54d1f7ee473988d65fe\` has parent \`c48c8c7282e2180a7fe043e85a328769aefafe36\`, and is **an ancestor of current \`codex/faltings-branch\`** (GitHub compare shows the current branch ahead with no divergence). It adds only:
- \`Verification/FaltingsOriginalFirstJetAudit.lean\`, issuing \`#print axioms\` for four \`complexFibrePrincipalOriginalFirstJet_*\` endpoints;
- \`docs/Faltings/FIRST_JET_CHECK_2026-10-13.md\`, reporting focused Lean 4.28 checks of the **unchanged** original first-jet producer and the companion audit, with ordinary axioms \`propext\`, \`Classical.choice\`, \`Quot.sound\`.

The report's valid scope is the original value/derivative first-jet map, constant evaluation, generator nonzero derivative under its ORIGINAL principal-ideal kernel hypothesis, and first-jet surjectivity under the same genuine Cartier-generator hypothesis. No independent Lean rerun was made in this current iteration, and this source-bound reported check does **not** prove the first-jet kernel equals the square of the original ideal, a length-two quotient, original degree-two universal divisor, determinant insertion, or the newly drafted symmetric-quotient descendants. No cherry-pick is necessary.

### Remaining gaps after iteration 40

| ID | Exact remaining mathematical producer | State |
|---|---|---|
| G-0 | Elaborate/kernel-check the new original symmetric-square chain (iterations 9–40) and upstream universal finite-flat divisor | U, unvalidated |
| J-0 | Original first-jet value/derivative map and surjectivity for a genuine Cartier generator of the evaluation kernel | **Reported focused Lean-checked, commit 74942d88**; no independent rerun here |
| J-1 | Identify the actual first-jet kernel with the square ideal, construct original length-two quotient, and compare to the collision fibre of the universal double | M |
| S1c/S1d | Original affine pair atlas and true local finite q_U | U 17–20 |
| S2a/S2b | Original nested invariant restrictions/triples, affine overlaps, fixed localization and norm-principal coverings | U 21–30 |
| S2b-C3/C4 | Original cartesian quotient-principal square, target Spec localization and full source-ring comparison | U 31–34 |
| S2b-D1 | Original nested quotient transition schemes and strict q/r/t triple squares | U 35 |
| S2b-D2 | Original source r_UV open immersion, norm preimages, localized quotient squares, conditional r_n isomorphism | U 36–39 |
| **S2b-D2 scheme equivariance** | True \`r_n≫τ_{V,n}=τ_{U,n}≫r_n\` and original Γ-ring equivariance | **U iteration 40** |
| **S2b-D2 fixed-ring equivalence** | **Under original image containment, transport r_n's actual sheaf-ring isomorphism equivariantly to an equivalence between the original local fixed subalgebras; retain the same source coefficient maps** | **M — next leaf** |
| S2b-D2 target iso | Use normalized fixed-localization maps to derive t_n genuine scheme isomorphism | M |
| S2b-D2 global open | Prove t_UV open immersion with the correct invariant quotient image | M |
| S2b-D3/S2c | Genuine mixed original U,V quotient overlaps and triple gluing; separated global Sym² and diagonal ramification | M |
| S3/S4 | Descend true original finite-flat universal double, Cartier ideal and universal degree-two divisor | M |
| I1–I3 | Original insertion sheaf/Čech/S6 H⁰/H¹, signs and metric determinant coherence | M |
| M1–M4 | Original global smooth Green O(p), Bergman area, theta/Picard descent | M |
| R1–R4 | True original arithmetic RR horizontal/vertical/infinite/principal generation | M |
| V1/H1 | Actual Haar/height/Hodge/component intersection/positivity | M |
| N1/N2 | Original Mumford/Noether section and elliptic η/δ/Quillen comparisons | M |
| Z1–Z4 | Genuine arithmetic divisor↔H⁰/unit, Green class zeta pole and covers | M |
| D1–D3 | Original 2021 semistable/plumbing Green, period and δ asymptotics | M |

**Next bisection:** prove the actual \`r_n.appTop\` is a bijective ℂ-algebra map when the same source-image-containment condition holds; combine the iteration-40 scheme-swap equivariance with the existing true localized \`ℂ\`-algebra actions to restrict it to fixed subalgebras. Only after this is attached to the iteration-30 and iteration-34 localization-map normalization should \`t_n\` be claimed a local quotient isomorphism.

**Acceptance:** source and ledger on existing \`codex/faltings-branch\`; source-only U. Independently reported checked first-jet endpoint J-0 recorded accurately and confined to its genuine scope; all other mathematical gaps preserved.


## Iteration 41 — true original localized Γ-algebra equivalence and equivariant fixed-ring transport (U)

**Starting HEAD:** \`36ded793d6742365d2da49d5f0215a5891d2d196\` (includes the already-ancestral focused first-jet commit \`74942d88\`).
**Source commit:** \`46c465fac304cda4aa317c9a4fd25adf551b2475\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedFixedEquiv.lean\`.

### Backward bisection and actual source amendment

The first missing S2b-D2 leaf after iteration 40 was to upgrade the **original restricted norm-source isomorphism** to a genuine equivalence on the original localized invariant regular-section rings. This requires simultaneous compatibility with the original base \`Spec ℂ\`, the actual sheaf \`Γ\` pullback and the actual scheme factor involutions; merely asserting two invariant rings have the same dimension is insufficient.

The new source:
1. Proves a generic \`originalInvolutiveFixedSubalgebra_equiv\`: an actual equivariant \`k\`-algebra equivalence \`φ:A≃ₐ[k]B\` induces an equivalence \`A^{τ_A}≃ₐ[k]B^{τ_B}\`, with the inverse constructed from \`φ.symm\` and verified fixed using the **true intertwining** equation. No reducedness, characteristic-zero or 2-invertibility assumption.
2. Proves the actual original restricted scheme map \`r_n:O_U→O_V\` is **over the same Spec ℂ** as the original B_U and B_V. The proof uses the original \`O_U.ι\`, \`O_V.ι\`, the literal \`r_n≫O_V.ι=O_U.ι≫r_UV\` equation and original \`r_UV\` base compatibility.
3. Forms the true localized sheaf section restriction as an actual ℂ-algebra homomorphism \`Γ(O_V,⊤)→ₐ[ℂ]Γ(O_U,⊤)\` using preexisting \`affineSectionPullbackAlgHom\` and **not** an unrelated abstract localization.
4. Uses the iteration-40 *original scheme-swap equivariance* to prove this same section algebra map intertwines the two **actual localized** ℂ-algebra involutions.
5. Under iteration-39's **exact original image-containment** hypothesis, the real scheme map \`r_n\` is an isomorphism, so its actual \`appTop\` is bijective. Pinned \`AlgEquiv.ofBijective\` converts this literal original section-ring map to a ℂ-algebra equivalence; apply the generic fixed-subalgebra equivalence to obtain the source-level candidate
\[
 \Gamma(O_V,\mathcal O)^{\tau_{V,n}}\ \simeq_{\mathbf C}\
 \Gamma(O_U,\mathcal O)^{\tau_{U,n}}.
\]

**Boundary:** this constructs an equivariant equivalence on the source-side **original localized sheaf fixed subalgebras**; it does not yet prove that the *specific quotient target transition* \`t_n:Q_U|D(n_U)→Q_V|D(n_V)\` is the scheme map corresponding to that equivalence. That further compatibility must be proved using the original normalized fixed-localization maps of iterations 30/34 and the actual ring map of the nested quotient t_UV. All new declarations remain **U**, uncompiled.

### Remaining gaps after iteration 41

| ID | Actual first unresolved producer | State |
|---|---|---|
| G-0 | Lean/parser/elaborator/kernel/axiom validation of all new symmetric-quotient candidates 9–41 | U; not run |
| J-0 | Original first-jet value and derivative map under actual evaluation kernel Cartier-generator condition, four axioms-audited endpoints in commit 74942d88 | Reported checked (no independent rerun in this iteration) |
| J-1 | Original square-ideal jet kernel, length-two quotient, collision comparison to actual universal divisor | M |
| S1c/S1d | Genuine original affine curve-pair atlas and local finite invariant quotient q_U | U 17–20 |
| S2a/S2b | Actual nested invariant-ring restriction, triple cocycle, original affine overlaps and true norm-basic localization | U 21–30 |
| S2b-C3/C4 | Original cartesian q_U norm-open, target Spec localization and exact local geometric/sheaftheoretic ring-map equality | U 31–34 |
| S2b-D1 | Original quotient target transitions with commuting q/r/t scheme square and cocycle | U 35 |
| S2b-D2 | Original source and quotient norm restriction, scheme isomorphism r_n under image containment, original restricted scheme-swap equivariance | U 36–40 |
| **S2b-D2 fixed Γ-equivalence** | Actual ℂ-algebra and involution-equivariant \`r_n.appTop\` isomorphism, resulting equivalence of the original localized *fixed* structure-sheaf rings | **U iteration 41** |
| **S2b-D2 target transition iso** | **Identify the literal normalized invariant-ring map induced by \`t_n\` with this same fixed Γ-equivalence, then prove \`t_n\` is an isomorphism of schemes.** | **M — first next leaf** |
| S2b-D2 global open | Show full t_UV is an open immersion with exact original quotient-open image | M |
| S2b-D3/S2c | Original mixed U,V quotient overlap isos, triple descent and separated global Sym²; diagonal ramification | M |
| S3/S4 | True original finite-flat universal degree-two D and Cartier ideal descent / universal divisor | M |
| I1–I3 | Original sheaf and Čech/S6 insertion exactness, H⁰/H¹, determinants, signs, norms | M |
| M1–M4 | Smooth global original Green O(p), Bergman measure, theta/Picard and metric insertion | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Original Haar/height/Hodge/vertical intersection positivity | M |
| N1/N2 | Original global Mumford/Noether section and elliptic η/δ/Quillen comparisons | M |
| Z1–Z4 | Actual divisor/H0-unit zeta lattice class pole and covering geometry | M |
| D1–D3 | Faltings 2021 real semistable family and moving Green/period/δ asymptotics | M |

**Next bisection:** use iterations 32–34 to identify each target quotient norm-basic chart with its exact true invariant sheaf localization. Under the iteration-41 source Γ equivalence, prove the resulting map on localized *invariant coefficients* is precisely \`ρ_{UV}\` and then equality on every localized element by \`IsLocalization.ringHom_ext\`. Only then derive the actual \`t_n\` scheme iso and begin open-immersion/gluing. No compile performed here.

**Acceptance:** directly committed on existing \`codex/faltings-branch\`, without new branch or Parshin edits. No Lean/Lake/CI or kernel certification of iteration-41 source.


## Iteration 42 — original nested invariant sheaf restriction square, with independently checked insertion update (U)

**Starting Faltings HEAD:** \`b5e3d276e40cbb31a5e026230c6fe97e72eb80c3\`, a concurrent original-point-insertion contribution after iteration 41.
**New source commit:** \`3a6967faa5f66a63de97a8408e122bcd392850cd\`.
**Source:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedFixedNaturality.lean\`.

### Exact rescan update

The concurrent \`b5e3d276\` includes \`RequestProject/Archimedean/ComplexFibreOriginalPointInsertionFiltration.lean\`, \`RequestProject/DRR/Divisor/DoubleInsertionCokernel.lean\`, support extraction \`InsertionKernel.lean\`, \`Verification/FaltingsOriginalPointInsertionFiltrationAudit.lean\`, and \`docs/Faltings/POINT_INSERTION_REUSE_2026-10-13.md\`. That source-bound report records **focused Lean 4.28 check** for the three original-point specialized endpoints, with the ordinary standard axioms, using the actual original \`Spec ℂ\`-valued points and original pulled-back coefficient sheaf:
- original point-insertion cokernel filtration *short exactness* including coincident points;
- first original cokernel projection identity;
- second original cokernel projection identity.

**Status: reported checked narrow P** for these exact three endpoints; no independent Lean rerun in this iteration. The report explicitly excludes identifying the total cokernel with the true product-ideal length-two original divisor, any H¹/cohomology/finite-model comparison, graded determinant signs, and full metric RR. These remain M/U as appropriate. No duplicate insertion proof was authored in this iteration.

### Bisection and source amendment S2b-D2

At iteration 41, a conditional actual original *source* norm-open isomorphism \`r_n:O_U≅O_V\` produced an equivariant ℂ-algebra equivalence on the localized fixed *sheaf* regular-function rings \`T_V≅T_U\`, where \`T_U=Γ(O_U,\mathcal O)^{τ_{U,n}}\`. But the existing quotient scheme transition \`t_n\` is dual to the nested invariant coefficients \`ρ_{UV}:S_V→S_U\`, not automatically to the produced \`T_V→T_U\`. The necessary missing producer is the **same original sheaf restriction naturality square**:
\[
\begin{CD}
S_V @>{\rho_{UV}}>> S_U\\
@V{\beta_V}VV @VV{\beta_U}V\\
T_V @>{\rho_n}>> T_U .
\end{CD}
\quad
S_i=\Gamma(B_i)^{τ_i},\quad
T_i=\Gamma(O_i)^{τ_i|O_i}.
\]
Iteration 42 constructs \`complexFibreOriginalSymmetricNormFixedRestriction\` and \`complexFibreOriginalSymmetricNestedNormFixedRestriction\` as **actual ℂ-algebra maps on the existing original sheaf fixed subalgebras**, using the literal original \`O.ι.appTop\` and \`r_n.appTop\` and the already proved real scheme-swap equivariance. It proves \`ρ_n ∘ β_V = β_U ∘ ρ_{UV}\` by applying the Γ functor to the ORIGINAL open commuting square \`r_n≫O_V.ι=O_U.ι≫r_{UV}\`, then restricting through the true fixed subalgebras. All nilpotent terms remain in the same carriers; no freely selected section coordinates are used.

This is a source-level necessary original normalization square, **not yet the full equality of quotient-localization ring maps**. The next producer transports it via the previously constructed canonical localization equivalences \`S_i[1/n_i]≅T_i\` and proves equality of ring homomorphisms on *all localized elements* using pinned \`IsLocalization.ringHom_ext\`.

### Remaining gaps after iteration 42

| ID | Exact first remaining producer | Status |
|---|---|---|
| G-0 | Lean/parser/elaborator/kernel/axiom validation of symmetric-quotient source 9–42 and inherited true D | U; uncompiled |
| J-0 | Original first-jet value/derivative surjectivity under actual Cartier generator, audit commit \`74942d88\` | Reported checked P, limited |
| I-0 | Original-point cokernel filtration short exactness and two projection squares, including coincident points; commit \`b5e3d276\` | **Reported focused checked P** |
| I-1 | Identify total original insertion cokernel with the actual product-ideal degree-two divisor, prove its H¹/Čech/S6 attachment, determinant sign and metric insertion | M |
| S1c/S1d | Original affine pair atlas and genuine local finite q_U | U 17–20 |
| S2a/S2b geometry | Nested invariant restrictions/cocycles, original affine overlaps and true fixed principal localization | U 21–30 |
| S2b-C3/C4 | Original cartesian norm square, target normalized localization and geometric/sheaf agreement | U 31–34 |
| S2b-D1 | Real quotient scheme transition t_UV and triple q/r/t equations | U 35 |
| S2b-D2 source | Original source open immersion, norm squares, conditional restricted source iso and equivariant fixed Γ-equivalence | U 36–41 |
| **S2b-D2 β naturality** | Actual original invariant restriction square \`ρ_n ∘ β_V=β_U ∘ ρ_{UV}\` on TRUE sheaf fixed subalgebras | **U source iteration 42** |
| **S2b-D2 localized map naturality** | **The two canonical original \`S_V[1/n_V]→S_U[1/n_U]\` maps agree: the one from \`Localization.awayMap ρ\`, and the one obtained by transporting the real \`T_V→T_U\` restriction through both fixed-localization equivalences.** | **M — next leaf** |
| S2b-D2 target iso | Under source containment, deduce the actual \`t_n\` is a genuine scheme iso | M |
| S2b-D2 global open | Prove \`t_{UV}\` open immersion and its exact quotient-open image | M |
| S2b-D3/S2c | Genuine mixed original U,V quotient overlap isomorphisms/triples; separated global Sym² and diagonal ramification | M |
| S3/S4 | Descend the original finite-flat universal degree-two D and Cartier ideal | M |
| M1–M4 | Actual original global smooth Green O(p), Bergman measure and theta/insertion metric comparison | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Haar/height/Hodge/component intersection/positivity | M |
| N1/N2 | Original global Mumford/Noether, elliptic η/δ/Quillen | M |
| Z1–Z4 | Original divisor/H⁰/unit zeta and class poles/covers | M |
| D1–D3 | Faltings 2021 true semistable plumbing and moving Green/period/δ | M |

**Next bisection:** prove that the exact original fixed \`β\` sheaf-localization maps commute with \`Localization.awayMap\` after inversion of the same invariant orbit norms, using the generic uniqueness of maps out of \`S_V[1/n_V]\`. Under iteration 41's source-image hypothesis the localized restriction becomes bijective; only then identify the actual t_n scheme map. Do not mistake the reported narrow insertion checks for completion of global insertion RR.

**Acceptance:** committed to existing Faltings branch, no new branch or Parshin edits, no Lean/Lake/CI run for iteration 42.


## Iteration 43 — true original nested orbit-norm localization map and invariant coefficient normalization (U)

**Starting HEAD:** \`370433f4e570f6658bd6e895b97a35c13fa7f3f6\`.
**Source commit:** \`73979bd49d877feff7b7a5d962a001826a03fabd\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedAwayMap.lean\`.

### Backward bisection and actual amendment

Iteration 42 constructs the naturality square between the *unlocalized* actual original invariant coordinate algebras S_V→S_U and the *localized sheaf fixed rings* T_V→T_U, for any genuine original nested affine opens U⊆V. The next missing object is the localized restriction itself, with its EXACT denominator dictated by the original chart.

For the true original invariant norm \`n_V=N_{τ_V}(v)∈S_V\`, the existing iteration-37 equality provides the actual norm \`n_U=N_{τ_U}(r_{UV}^*v)=ρ_{UV}(n_V)∈S_U\`. The new source constructs
\[
 \rho_{UV,n}:
   \operatorname{Localization.Away}(n_V:S_V)
       \longrightarrow
   \operatorname{Localization.Away}(n_U:S_U)
\]
using the pinned \`Localization.awayMap\` of the ACTUAL earlier \`ρ_{UV}:S_V→S_U\`. Its target is transported by the **already proved** norm equality, rather than choosing a synthetic second denominator.

The coefficient normalization theorem \`complexFibreOriginalSymmetricNestedNormAwayMap_coefficients\` proves
\[
 \rho_{UV,n}(s/1)=\rho_{UV}(s)/1
\]
for every actual invariant section s∈S_V. Its proof uses the pinned \`IsLocalization.map_comp\` and the literal original fixed-ring restriction. The statement retains all nilpotents, nonclosed points and actual C-algebra structure from the original B_U,B_V sheaf rings.

This is a source-level producer of the **specific nested quotient localization map**, but it does not yet show the *same* map corresponds to the original source-side localized Γ restriction after applying both iteration-30 fixed-localization equivalences. The missing next equality will be proved using the iteration-42 β square and \`IsLocalization.ringHom_ext\`. No target t_n isomorphism is asserted here.

### Remaining gaps after iteration 43

| ID | First missing mathematical producer | Status |
|---|---|---|
| G-0 | Elaborate, kernel/axiom-check original symmetric-square sources 9–43; no current source-bound receipt | U |
| J-0 | Original Cartier-generator first-jet surjectivity, commit 74942d88 | Reported focused checked P |
| I-0 | Actual original complex-point cokernel short exact filtration and two projection squares, commit b5e3d276 | Reported focused checked P |
| I-1 | Product-ideal double-point quotient identification, H¹/cohomology, determinant and norm insertion | M |
| S1c/S1d | Actual original pair cover and finite invariant q_U | U 17–20 |
| S2a/S2b | Original invariant restriction/cocycle, genuine fixed localization and stable affine norm-basic cover | U 21–30 |
| S2b-C3/C4 | Cartesianness of actual q_U principal norm-open, normalized Spec quotient and exact fixed-sheaf ring-map agreement | U 31–34 |
| S2b-D1 | Nested quotient scheme transition t_UV, true triple q/r/t squares | U 35 |
| S2b-D2 | Actual source and quotient norm opens, localized squares, conditional original source iso and equivariant local Γ fixed equivalence | U 36–41 |
| S2b-D2 β naturality | Actual original fixed section restriction square \`ρ_n β_V=β_U ρ_{UV}\` | U 42 |
| **S2b-D2 localized ρ** | Correct original \`S_V[1/n_V]→S_U[1/n_U]\` from same original norm and coefficient map, with \`ρ_n(s/1)=ρ(s)/1\` | **U iteration 43** |
| **S2b-D2 full localized square** | **Prove original \`e_U∘ρ_{UV,n}=ρ_{n,\Gamma}∘e_V\` on all localized elements, where e_i are the canonical original \`S_i[1/n_i]≅Γ(O_i)^{τ_i}\` from iteration 30** | **M, next first leaf** |
| S2b-D2 target iso | Under original image containment, derive t_n actual scheme iso from full normalized fixed-ring comparison | M |
| S2b-D2 global open | Prove t_UV is open immersion; identify its exact original quotient-open image | M |
| S2b-D3/S2c | Original arbitrary U,V quotient overlap/triple gluing; global separated Sym², quotient universality and diagonal ramification | M |
| S3/S4 | Descend original finite-flat universal double, Cartier ideal, universal effective divisor | M |
| M1–M4 | Original global Green O(p), Bergman/Hodge area and theta/insertion isometry | M |
| R1–R4 | Original arithmetic RR horizontal, vertical, infinite, principal | M |
| V1/H1 | True Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Original Mumford/Noether and elliptic eta/δ/Quillen | M |
| Z1–Z4 | Original divisor↔H⁰/unit zeta, class pole and covers | M |
| D1–D3 | Faltings 2021 moving semistable plumbing/Green/period/δ | M |

**Next bisection:** use a GENERAL localization-map uniqueness lemma for two \`S_V[1/n_V]→T_U\` homomorphisms which coincide on S_V. Apply it to (1) the original nested localized quotient restriction followed by \`e_U\), and (2) \`e_V\` followed by the true restricted source fixed Γ-ring map. Iteration 42 proves the equality on coefficients and iteration 43 gives the exact canonical localization map. After equality on all elements, use iteration 41's conditional bijective fixed Γ map to deduce localized quotient ring bijectivity. Do not claim target isomorphism until the actual scheme comparison is attached.

**Acceptance:** U source committed to original Faltings branch, no new branch, no Parshin work, no Lean/Lake/CI/kernel certification.


## Iteration 44 — full original nested invariant localization/sheaf comparison and conditional ring bijection (U)

**Starting HEAD:** \`49e267c23a9785f6eca13171afccbb359c2e6893\`.
**Source commit:** \`255b110b7ae3e04b5310e965467008af45998e72\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedLocalizedAgreement.lean\`.

### Backward bisection and actual amendment

Iteration 43 constructs the LITERAL original nested quotient localization ring hom
\[
  \rho_{UV,n}:S_V[1/n_V]\to S_U[1/n_U],
  \qquad
  n_V=N_{\tau_V}(v),\quad n_U=N_{\tau_U}(r_{UV}^*v).
\]
Iteration 42 supplies the unlocalized original fixed-\(\Gamma\) sheaf square
\[
     m\circ \beta_V=\beta_U\circ \rho_{UV}
     \quad \text{in } \operatorname{AlgHom}_{\mathbf C}(S_V,T_U),
\]
where \(\beta_i:S_i\to T_i=\Gamma(O_i)^{\tau_i|O_i}\) is the actual structure-sheaf restriction and m is induced from the true original restricted scheme map \(r_n:O_U\to O_V\). Iteration 30 independently constructed the canonical original \(S_i\)-algebra equivalences \(e_i:S_i[1/n_i]\simeq T_i\).

**The first missing full normalized localized square is now sourced:**
1. \`complexFibreOriginalSymmetricNestedNormFixedSheafTransport\` builds the ACTUAL ring map \(e_U^{-1}\circ m\circ e_V:S_V[1/n_V]\to S_U[1/n_U]\), preserving the same original \(\Gamma\) maps and original restricted scheme involutions.
2. \`complexFibreOriginalSymmetricNestedNormAwayMap_agrees_fixedSheaf\` proves
\[
  \boxed{\rho_{UV,n}=e_U^{-1}\circ m\circ e_V}
\]
by applying pinned \`IsLocalization.ringHom_ext (Submonoid.powers n_V)\`. The necessary equality on each \(s/1\) follows from the EXACT original unlocalized fixed sheaf square (iteration 42), the true norm localization coefficient equation (iteration 43) and \`e_i.commutes\`. The proof is not based on generic rhetoric that the maps are "canonical"; it checks the same original coefficient and uses the universal localization uniqueness.
3. Under iteration-39's original \`O_V=D_{B_V}(n_V)\subset \operatorname{range}(r_{UV})\`, the actual restricted original source scheme map \(r_n\) is an isomorphism, hence iteration 41 gives the genuine equivariant fixed \(\Gamma\) equivalence \(m:T_V\simeq T_U\). The new conditional \`...NestedNormAwayMap_bijective\` deduces bijectivity of \(\rho_{UV,n}\), by composition with the *same* original \(e_V,e_U\).

**Status U — uncompiled.** This is a source-level ring-bijection producer for S2b-D2, not yet an identification of the **specific scheme morphism** \`t_n:D_{Q_U}(n_U)\to D_{Q_V}(n_V)\` with \`Spec(\rho_{UV,n})\` under the pinned \`basicOpenIsoSpecAway\`. That map naturality square and the resulting \`IsIso t_n\` are the next critical mathematical producer, not automatic at this stage. In addition the full open immersion of \(t_{UV}\) still needs its local cover argument.

### Remaining gaps after iteration 44

| ID | First unresolved producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certification of sources 9–44; new dependent instance/coherence steps remain unchecked | U |
| J-0 | Actual first-jet affine Cartier generator and value/derivative surjectivity | Narrow reported checked, 74942d88 |
| I-0 | Original-point cokernel short exact filtration and two projection identities | Narrow reported checked, b5e3d276 |
| I-1 | Actual product-ideal geometric length-two cokernel, original H¹/finite derived model, graded determinant/norm | M |
| S1c/S1d | Genuine original pair atlas, finite local quotient q_U and swap | U 17–20 |
| S2a/S2b | Original invariant ring restriction and affine-norm covering, canonical fixed-ring localization | U 21–30 |
| S2b-C3/C4 | Cartesianness and normalizations of local q_U norm-basic open and original sheaf restricted ring maps | U 31–34 |
| S2b-D1 | Actual original nested quotient t_UV and q/r/t triple squares | U 35 |
| S2b-D2 source | Original r_UV open immersion, norm opens, restricted source iso and equivariant Γ fixed equivalence | U 36–41 |
| S2b-D2 nested β | Exact original nested fixed sheaf square | U 42 |
| S2b-D2 nested localization | True norm-localization ring map and coefficient agreement | U 43 |
| **S2b-D2 full normalized square** | **Original nested \(\rho_{UV,n}=e_U^{-1}me_V\) on ALL localized elements** and bijectivity under true source image containment | **U iteration 44** |
| **S2b-D2 scheme iso** | **Identify the ACTUAL target transition \(t_n\) under canonical \(D(n)\simeq \operatorname{Spec}(S[1/n])\) with \(\operatorname{Spec}(\rho_{UV,n})\), then deduce real \`IsIso t_n\` under original image containment.** | **M — next first leaf** |
| S2b-D2 global openness | Original t_UV is an open immersion with correct quotient image | M |
| S2b-D3/S2c | Mixed original affine-chart quotient overlap isos/triples, global separated Sym² and diagonal ramification | M |
| S3/S4 | Descend actual original finite-flat double D with Cartier ideal to universal degree-two divisor | M |
| M1–M4 | Global original smooth Green O(p), canonical Bergman/Hodge area, theta/metric insertion | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR | M |
| V1/H1 | Original Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Original Mumford/Noether and elliptic η/δ/Quillen | M |
| Z1–Z4 | True divisor/H0-unit zeta/lattice pole/cover | M |
| D1–D3 | Faltings 2021 moving semistable curve/plumbing Green/period/δ | M |

**Next bisection:** use the pinned \`basicOpenIsoSpecAway\` and the \`originalSchemePullbackOpenMap_fac\` for \`t_{UV}\` to prove the normalized scheme transition is the actual \`Spec.map\` of the SAME original \(\rho_{UV,n}\). Compare its section map after applying \`Scheme.ΓSpecIso_inv_naturality\`, and use \`IsLocalization.ringHom_ext\` if needed. Only then use the actual conditional bijection to certify scheme-level local isomorphism and work toward global quotient openness.

**Acceptance:** source committed to existing Faltings branch; no Lean/Lake/CI/kernel or axiom check in this iteration, no Parshin edits.


## Iteration 45 — actual original normalized quotient target transition is a SCHEME isomorphism locally (U)

**Starting HEAD:** \`4a50cfc870dea45d59ae52883a5c60102df01da9\`.
**Source commit:** \`6c03198c6b4266634a996f5167a646bd0c658bfb\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedTargetIso.lean\`.

### Backward bisection and concrete source amendment

The first missing S2b-D2 producer is **not** abstract bijectivity of the fixed invariant rings, but a scheme-level proof that the specific quotient transition
\[
 t_n:\operatorname{Spec}(S_U)|_{D(n_U)}
      \longrightarrow \operatorname{Spec}(S_V)|_{D(n_V)}
\]
from the original \`t_{UV}:Q_U→Q_V\` is an **isomorphism** whenever the real original \`D_{B_V}(n_V)\` is contained in the genuine image of \`B_U→B_V\`.

The pinned Mathlib \`SpecMapRestrictBasicOpenIso\` (\`Mathlib.AlgebraicGeometry.AffineScheme\`, for the pinned version) identifies the literal restriction of \`Spec.map f\`, with \`f:S_V→S_U\`, to the actual target basic open \`D(n_V)\` with \`Spec.map(Localization.awayMap f n_V)\`. This avoids any invented quotient atlas, any unproved statement that the original basic-open source/target morphisms are the same, and any reimplementation of the localization comparison.

This iteration constructs:

1. \`complexFibreOriginalSymmetricNestedNormQuotientMap_eq_restrict\`: the SPECIFIC source-defined \`t_n\` from iteration 38 equals the genuine \`t_{UV} ∣_ D_{Q_V}(n_V)\` after the canonical original source-open \`Scheme.isoOfEq\` of the previously proved preimage equality. The proof cancels the actual target basic-open immersion using the literal source map's factorization and pinned \`morphismRestrict_ι\`.
2. \`complexFibreOriginalSymmetricNestedNormQuotientMap_isIso\`: uses the true fixed-ring localized bijection from iteration 44 to install \`IsIso (CommRingCat.ofHom (Localization.awayMap f n_V))\`, hence \`IsIso\` on its actual Spec scheme map; then transfers \`IsIso\` through \`SpecMapRestrictBasicOpenIso\` and the original \`Scheme.isoOfEq\`. This is a source-level derivation of the REAL quotient target localized scheme isomorphism, not a pointwise argument.

**Exact premise:** \`D_{B_V}(n_V) ≤ opensRange(r_{UV})\` on the genuine original pair schemes. This is the original scheme-image condition from iterations 39–41 and NOT an artificial condition on a chosen polynomial invariant quotient model.

**Status U, NOT checked:** this is new source only and was not parsed, elaborated, compiled, kernel checked or subjected to \`#print axioms\`. The major next producer is upgrading this family of conditional norm-basic **local target isomorphisms** into a genuine full quotient transition open immersion with the exact quotient image. The local theorem does not by itself prove the required target cover/surjectivity of the original integral quotient.

### Remaining gaps after iteration 45

| ID | First missing original mathematical producer | Status |
|---|---|---|
| G-0 | Focused Lean elaboration/kernel/axiom certification for all original symmetric quotient sources 9–45, particularly the new dependent localization/open-source comparisons | U; no build |
| J-0 | Original first-jet surjectivity for actual Cartier point, commit 74942d88 | Narrow reported checked P |
| I-0 | Original-point double insertion cokernel short exact row and projection identities, b5e3d276 | Narrow reported checked P |
| I-1 | Genuine product-ideal double quotient comparison, H¹ cohomology attachment, graded determinant signs and metric | M |
| S1c/S1d | Original affine U×U product cover and actual finite local quotient q_U | U 17–20 |
| S2a/S2b | Nested original invariant restrictions, affine intersections, stable norm-principal cover and fixed-ring localizations | U 21–30 |
| S2b-C3/C4 | Cartesian original q_U norm-open; normalized Spec-localization and original Γ/sheaf ring-map identities | U 31–34 |
| S2b-D1 | Actual original quotient target t_UV and strict q/r/t triple squares | U 35 |
| S2b-D2 (source) | Real nested source r_UV is open immersion and norm-open source iso under exact containment; equivariant sheaf fixed-ring iso | U 36–41 |
| S2b-D2 (normalized local ring) | True β naturality, norm-localization map and its identity with actual Γ fixed transport; conditional ring bijection | U 42–44 |
| **S2b-D2 (target local iso)** | **The specific restricted quotient transition \`t_n\` is an actual scheme iso under original source image containment, via the pinned \`SpecMapRestrictBasicOpenIso\`.** | **U source added iteration 45** |
| **S2b-D2 global target openness** | **Prove that the original quotient \`q_U\` has the necessary prime-level image-lifting/surjectivity; cover all Q_U by inverse images of genuine invariant norm-basic opens \`D_QV(n)\` lying inside the image of original B_U; use the iteration-45 local iso and Mathlib local open-immersion criterion to deduce \`IsOpenImmersion t_UV\`.** | **M — first next leaf** |
| S2b-D3 | Mixed U,V quotient overlap isos and triple cocycles, actual effective scheme/sheaf gluing | M |
| S2c | Global separated original \`Sym² X_C\`, genuine quotient universal property and diagonal ramification | M |
| S3,S4 | Descend original universal finite-flat double D with true Cartier ideal and effective degree-two universal divisor | M |
| M1–M4 | Actual original smooth Green O(p), normalized Bergman/Hodge measure and insertion/theta metric | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Haar/height/Hodge/component intersection positivity | M |
| N1/N2 | Original Mumford/Noether global section and elliptic η/δ/Quillen constants | M |
| Z1–Z4 | Actual original divisor/H⁰/unit, arithmetic Green/zeta class pole and covers | M |
| D1–D3 | Faltings 2021 semistable/plumbing family, moving Green, period and δ | M |

**Next bisection:** prove exact original \`q_U:B_U→Spec S_U\` surjectivity/going-up (via its true integral fixed-subalgebra embedding and pinned lying-over theorem), then lift arbitrary target scheme points into B_U; use the original invariant-principal finite-orbit cover of the stable open \`range(r_{UV})⊆B_V\` to produce local target norm-basic opens lying inside it. Their preimages cover Q_U; iteration 45 shows the quotient transition is an isomorphism on each such open. Only then infer global target open immersion and proceed to mixed overlap gluing.

**Acceptance:** source committed to existing Faltings branch without new branch, Parshin edits, Lean/Lake/CI or kernel proof receipt.


## Iteration 46 — original local finite invariant quotient q_U is surjective by TRUE integral lying-over (U)

**Starting HEAD:** \`eacbcb660bfbaf270fc9361a65e3f484818ef42c\`.
**Source commit:** \`92ddfabc12a0656b523d0626adc3a514950f2b8c\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientSurjective.lean\`.

### Backward bisection and source amendment

After iteration 45 there is a local isomorphism of the specific **original quotient target** restriction over any invariant norm-basic open whose preimage in original B_V lies inside the open image of B_U→B_V. The next gate to prove full t_UV openness is to cover ALL points of Q_U by those restricted quotient opens. This needs actual **prime-spectrum surjectivity** of the original local quotient q_U:B_U→Q_U, not just finite-ness: without that, a target Q_U point might have no original source point to which the norm-basic orbit avoidance can be applied.

For the genuine original B_U=U×_ℂU, original Γ ring A_U, original involution τ_U, and its fixed subalgebra S_U=A_U^{τ_U}:
1. The literal \`Subalgebra.val:S_U→A_U\` is injective, since its carrier consists of actual fixed original section-ring elements, not an abstract quotient type.
2. The *existing explicit original quadratic equation* \`X²-Tr_τ(a)X+Nm_τ(a)=0\` for each a∈A_U proves \`Algebra.IsIntegral S_U A_U\`, hence the literal inclusion ring hom is integral, without assuming A_U reduced, a domain, or finite-free of rank 2.
3. Apply pinned Mathlib \`RingHom.IsIntegral.comap_surjective\`, which is a genuine *lying-over* theorem for integral injective ring maps. It proves surjectivity on ALL prime spectra of the actual fixed subalgebra.
4. Transport this along the previously constructed ORIGINAL affine-scheme comparison \`B_U.isoSpec:B_U≅Spec A_U\` and the true q_U definition. The new \`complexFibreOriginalSymmetricPairQuotientChart_surjective\` is a source-level scheme-point surjectivity producer, not a closed-complex-point or analytic-topology assertion.

This is **U uncompiled**, not a verified branch-wide prime-lifting receipt. The next missing leaf is to show the real original open image \`O=range(B_U→B_V)\` is stable under the true scheme transposition τ_V, apply the iteration-27 original invariant-principal open cover to O, and use this new q_U surjectivity and the real q/r/t square to obtain a cover of **all Q_U** by inverse images of quotient invariant norm-basic opens \`D_{Q_V}(n_V)\` with original D_{B_V}(n_V)⊆O.

### Remaining gaps after iteration 46

| ID | Exact first missing original producer | Status |
|---|---|---|
| G-0 | Focused Lean elaboration/kernel/axiom certification of source-only symmetric quotient chain 9–46 | U, not run |
| J-0 | True first-jet Cartier value/derivative surjectivity | Reported narrow checked P, 74942d88 |
| I-0 | Original complex-point cokernel short exact filtration and projection equations | Reported narrow checked P, b5e3d276 |
| I-1 | Identify original total insertion quotient with product-ideal degree-two Cartier quotient, cohomology/H¹ and determinant | M |
| S1c/S1d | Original affine ordered pair atlas and local finite q_U | U 17–20 |
| S2a/S2b | Nested fixed-ring restriction and cocycles; orbit principal cover and fixed-localization theorem | U 21–30 |
| S2b-C3/C4 | Cartesian quotient basic-open square, target localization and true localized sheaf map normalization | U 31–34 |
| S2b-D1 | Genuine original target transition t_UV and cocycles | U 35 |
| S2b-D2 | True nested source open charts and conditionally isomorphic norm opens; fixed sheaf action | U 36–41 |
| S2b-D2 rings | Original nested β-natural square, fixed localization map, full normalized comparison and conditional bijection | U 42–44 |
| S2b-D2 target local | Real original norm-basic target scheme transition t_n is iso under source containment | U 45 |
| **S2b-D2 lying-over** | q_U onto ALL scheme points, from true original integral injective fixed-coordinate inclusion | **U source added iteration 46** |
| **S2b-D2 target cover** | **Prove real image O=range(r_UV) stable under original τ_V, produce norm-basic cover of O and prove the corresponding quotient norm-basic preimages cover ALL Q_U using this q_U surjectivity and the actual q/r/t square** | **M — first next leaf** |
| S2b-D2 global open | Use target cover and local iso to prove t_UV is an actual open immersion with exact image | M |
| S2b-D3 | Mixed original U,V quotient overlaps, triple descent and effective scheme gluing | M |
| S2c | Genuine separated global Sym² and universal categorical quotient and diagonal ramification | M |
| S3/S4 | Descend actual finite-flat original universal double D with Cartier ideal and universal effective divisor | M |
| M1–M4 | Original global Green O(p), normalized Bergman/Hodge measure, theta/determinant norm comparison | M |
| R1–R4 | Horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Original Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Same original Mumford/Noether section and elliptic eta/δ/Quillen | M |
| Z1–Z4 | Actual divisor↔H0/unit, Green lattice zeta class pole/cover geometry | M |
| D1–D3 | Faltings 2021 moving semistable plumbing/Green/period/δ | M |

**Next iteration:** prove the original stable-image identity \`τ_V ⁻¹ᵁ (r_UV.opensRange)=r_UV.opensRange\` from original involution and actual equivariance, not from pointwise pair notation. Then use iteration-27 invariant-principal cover to obtain original n∈A_V^τV and norm-basic D(n)⊂O around ANY real source image point. Finally descend this cover via q_U lying over, the real q/r/t square and existing norm-open equalities to Q_U.

**Acceptance:** source committed to same branch, no new branch, Parshin edits, Lean/Lake/CI/kernel or axiom certificate.


## Iteration 47 — original nested source-image swap stability and NORM-WITNESSED invariant basic neighborhoods (U)

**Starting HEAD:** \`93be8514262fd91eb627050533f54adcc5e7d323\`.
**Source commit:** \`14d10438fc08bb05f0470276d17a214d1cf60ffe\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNormCoverWitness.lean\`.

### Bisection, concrete mathematical producer and correction of the covering constraint

At iteration 46, the actual original local invariant quotient \`q_U:B_U→Q_U\` is source-proved surjective on all scheme points by integral lying-over. Its planned application needed a cover of the actual original source image \`O=range(r_UV)⊆B_V\` by principal opens D(n) with n in the fixed subalgebra. **However:** iteration 45's normalized target local-isomorphism theorem expects \`n=N_{\tau_V}(v)=v\,\tau_V(v)\` with an actual original *section witness* v. The previous generic stable-open cover of iteration 27 returns merely some fixed n, not necessarily a proof-relevant witness of that form. The two are not interchangeable for the current Lean critical path.

Iteration 47 repairs this precise gap by producing norm-WITNESSED opens, not another abstract quotient cover:
1. For true original nested U⊆V, the original r_UV:B_U→B_V is an actual open immersion, and its image \`r_UV.opensRange\` is a genuine Zariski open. From the real equivariance \`r_UV≫τ_V=τ_U≫r_UV\` and \`τ_V²=id\`, the new \`complexFibreOriginalSymmetricNestedChartRange_swap_fixed\` proves the **literal scheme-open equality** \`τ_V ⁻¹ᵁ O=O\`, not only invariance of complex-rational-point support.
2. Strengthen the prior two-ideal avoidance producer to \`originalInvolutiveStableIdeal_exists_normWitness\`: for a true τ-stable ideal J not contained in a prime P, explicitly choose a∈J avoiding both P and τ^{-1}P. Its actual orbit product aτ(a) lies in J and outside P. The result returns a itself, the necessary witness.
3. For any ACTUAL scheme point p in any stable open O⊆B_V, take the literal ideal \`J(O)={a∈Γ(B_V):D(a)⊆O}\` from iteration 27. Use true affine prime detection, the new witnessed prime avoidance and the already constructed actual norm-open to produce a real section v∈Γ(B_V) with
\[
 p\in D_{B_V}(N_{\tau_V}(v))\subseteq O.
\]
This keeps the same explicit norm section accepted by iteration 45's source-conditional quotient chart iso and avoids conflating arbitrary fixed elements with pure orbit products. No genus-zero/synthetic polynomial model or reduced-point assumption is made.

**Status U:** this is an uncompiled source candidate; it prepares the exact witness needed to cover the quotient Q_U in the next iteration, not itself a proof of global quotient openness.

### Remaining gaps after iteration 47

| ID | Exact first missing original producer | Status |
|---|---|---|
| G-0 | Lean/kernel/API/axiom checks of the full original symmetric-quotient source chain through 47 | U; unchecked |
| J-0 | Original first-jet Cartier value/derivative surjectivity | Narrow reported checked P, 74942d88 |
| I-0 | Original-point cokernel short exact filtration and original projection equations | Narrow reported checked P, b5e3d276 |
| I-1 | Actual product-ideal length-two quotient comparison, H¹/derived insertion and determinant/sign/norm | M |
| S1c–S2b | Original pair atlas, finite local q_U, invariant restrictions and localization | U 17–30 |
| S2b-C3/C4 | Cartesian target norm opens, Spec normalization and geometric/sheaf map equality | U 31–34 |
| S2b-D1 | True nested quotient transitions and q/r/t triples | U 35 |
| S2b-D2 | Source and quotient norm opens, source iso, fixed Γ transport, normalized ring bijection and target local scheme iso | U 36–45 |
| S2b-D2 quotient lift | Local q_U surjectivity by actual integral injective invariant ring inclusion | U 46 |
| **S2b-D2 norm cover witness** | Source-image swap stability plus true original v with p∈D_BV(Nτ(v))⊆O for every p∈stable O | **U iteration 47** |
| **S2b-D2 quotient target cover** | **Use q_U surjectivity, original scheme q/r/t square and norm witness theorem to show inverse images of Q_V norm basic opens D_QV(Nτ(v)) with D_BV(Nτ(v))⊆range(r_UV) cover *all* Q_U.** | **M — next first leaf** |
| S2b-D2 full t_UV openness | Use target norm cover and local iso to prove real IsOpenImmersion t_UV | M |
| S2b-D3 | Mixed actual U,V quotient overlaps and triple cocycles, effective gluing | M |
| S2c | Global separated original Sym², quotient property and diagonal ramification | M |
| S3/S4 | Descend true original finite-flat universal double D and Cartier divisor | M |
| M1–M4 | Original global smooth Green O(p), canonical Bergman/Hodge area, theta/insertion isometry | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Haar/height/Hodge/intersection/effectivity/positivity | M |
| N1/N2 | Original global Mumford/Noether, elliptic η/δ/Quillen | M |
| Z1–Z4 | Original divisor/H⁰/unit lattice, Green zeta class pole/covers | M |
| D1–D3 | Faltings 2021 semistable/plumbing family, moving Green/period/δ | M |

**Next bisection:** define the indexed family of actual quotient open subsets \`t_UV ⁻¹ᵁ D_QV(NτV(v))\`, restricting to v for which the *original* D_BV(NτV(v))⊆range(r_UV). To prove their \`iSup=⊤\` on Q_U, lift every target point y via q_U surjectivity to x∈B_U, apply the original norm-witness theorem at r_UV(x), and transfer membership from the source D_BV(NτV(v)) through the literal q/r/t scheme square and the iteration-31 q-basic-open preimage equality. Then apply local isomorphism of the specific restricted t_n from iteration 45 and pinned Zariski-local source criterion to prove full t_UV openness.

**Acceptance:** source + separate gap entry committed on the existing Faltings branch, no Lean/Lake/CI or kernel proof receipt, no Parshin work.


## Iteration 48 — original quotient Q_U covered by TRUE norm-basic local-isomorphism domains (U)

**Starting HEAD:** \`1e659fc52e4993359e24ae2f02babd4c8fb73b04\`.
**Source commit:** \`c80131eeb084941708238a0bbd96e66d47f9f4fd\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedQuotientNormCover.lean\`.

### Actual backward bisection and source amendment

Iteration 45 proves that the original nested quotient target scheme map \(t_n:D_{Q_U}(n_U)\to D_{Q_V}(n_V)\) is an isomorphism whenever the original norm-principal source open \(D_{B_V}(n_V)\) lies inside the actual original ordered-product chart image O=image(B_U→B_V). What remained missing for the full open-immersion theorem was a **cover of ALL scheme points of Q_U by those specific domains**, not merely a cover of the image O inside B_V.

This iteration builds exactly that quotient cover:
1. Define the actual original stable image open \`complexFibreOriginalSymmetricNestedChartImageOpen C σ hUV\` using the SAME original open immersion \(r_{UV}:B_U\to B_V\).
2. By the true original lying-over result of iteration 46, every point \(y\in Q_U=\operatorname{Spec}\Gamma(B_U)^{\tau_U}\) has a preimage \(x\in B_U\) under the SAME original finite quotient chart map \(q_U\).
3. The point \(r_{UV}(x)\) belongs to O. Iteration 47's source-level stable-image theorem and NORM-WITNESSED two-prime avoidance supply a genuine regular function \(v\in\Gamma(B_V)\) with
\[
 r_{UV}(x)\in D_{B_V}\bigl(N_{\tau_V}(v)\bigr)
    \subseteq O.
\]
4. The exact original q_V basic-open preimage equality from iteration 31 and the full original q/r/t scheme commuting square from iteration 35 imply
\[
 t_{UV}(y)=q_V(r_{UV}(x))
    \in D_{Q_V}(N_{\tau_V}(v)).
\]
Thus \(y\) belongs to the open inverse image \(t_{UV}^{-1}D_{Q_V}(N_{\tau_V}(v))\).
5. Take the Zariski supremum over ALL genuine original v whose norm-basic source open lies inside O. The new \`complexFibreOriginalSymmetricNestedQuotientNorm_preimage_cover\` proves the literal OPEN EQUALITY
\[
 \boxed{
 \bigvee_{\substack{v\in\Gamma(B_V)\\
          D_{B_V}(N_{\tau_V}(v))\subseteq O}}
 t_{UV}^{-1} D_{Q_V}(N_{\tau_V}(v))
   =\top_{Q_U}.}
\]
This is not merely a finite or generic-point cover; it covers all original quotient target scheme points through genuine original prime-spectrum lifting.

**Status U — NOT compiled.** No source-bound Lean elaboration, kernel/axiom, CI or full branch check is claimed. The next first leaf is finally the genuine **global open immersion of the specific original quotient transition** \`t_UV\`: use this exact source-cover identity and iteration 45's \`IsIso(t_n)\` on each member to invoke a pinned Zariski-local-on-source theorem for \`IsOpenImmersion\`, taking care that \`t_n\` is the SAME restricted morphism (iteration 38/45), not an unrelated chart equivalence.

### Remaining gaps after iteration 48

| ID | First unresolved original producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certification of original symmetric-square source 9–48 and inherited double D | U, no build |
| J-0 | Original Cartier first-jet surjectivity and actual point coefficients | Narrow reported checked P, 74942d88 |
| I-0 | Original complex point insertion cokernel short exact row/projection squares | Narrow reported checked P, b5e3d276 |
| I-1 | True original product-ideal length-two quotient, actual H¹/Čech/S6 and determinant/norm insertion | M |
| S1c/S1d | Original affine ordered-product atlas and local finite invariant q_U | U 17–20 |
| S2a/S2b | Original nested invariant restrictions/triples, stable principal norm cover, true fixed localization | U 21–30 |
| S2b-C3/C4 | Original q_U cartesian principal-open, target Spec normalization and genuine geometric/sheaf map agreement | U 31–34 |
| S2b-D1 | Original nested quotient scheme transition and q/r/t triple squares | U 35 |
| S2b-D2 source | Genuine nested original source open immersion, norm-open squares, conditional source iso and equivariant local fixed-ring iso | U 36–41 |
| S2b-D2 normalized | Original nested β naturality, actual norm-localized restriction, Γ-fixed localization agreement and ring bijection | U 42–44 |
| S2b-D2 local target | Original target norm-open transition \`t_n\` a scheme iso under true source-image containment | U 45 |
| S2b-D2 lying over | Original q_U surjective by actual integral injective fixed ring | U 46 |
| S2b-D2 norm witnesses | Original nested source-image stable under scheme swap and true orbit-norm basic neighborhood for every point | U 47 |
| **S2b-D2 quotient-cover** | Actual Zariski iSup over \`t_UV⁻¹D_QV(NτV(v))\` for real v with original norm basic open contained in source image equals \`⊤\` on all Q_U | **U source iteration 48** |
| **S2b-D2 target open immersion** | **Prove \`IsOpenImmersion t_UV\` by Zariski-local-on-source descent from exact target covering and local \`IsIso t_n\`, using the SAME true t_UV scheme restriction.** | **M — next first leaf** |
| S2b-D3 | Actual mixed U,V quotient overlap isos/triple cocycles and effective scheme gluing | M |
| S2c | Separated original global Sym², geometric quotient/coequalizer property and diagonal ramification | M |
| S3/S4 | Descend true finite-flat universal double D and Cartier ideal to universal effective divisor | M |
| M1–M4 | Original global smooth Green O(p), genus-normalized Bergman measure, theta/insertion metric | M |
| R1–R4 | True original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Genuine Haar/height/Hodge/component intersection positivity | M |
| N1/N2 | Original global Mumford/Noether same section and elliptic η/δ/Quillen | M |
| Z1–Z4 | Actual divisor↔H0/unit, Green zeta class pole and covering geometry | M |
| D1–D3 | Faltings 2021 semistable moving family, Green/period/δ | M |

**Next bisection:** inspect pinned Mathlib \`IsOpenImmersion\` local source criterion (or its morphism-property-local variant) and use the **specific original** \`t_UV\` with its actual preimages of the invariant norm-basic opens, together with iteration 45's conditional \`IsIso\` theorem. Avoid proving a disjointness assumption on U,V: the original curve is irreducible and overlaps are genuine. After global openness is sourced, derive mixed Q_U/Q_V overlap gluing through the already constructed original affine intersection T=U∩V and strict quotient transition cocycles.

**Acceptance:** source+ledger committed on same branch, no new branch, Parshin edits or Lean/Lake/CI/kernel certification.


## Iteration 49 — global injectivity of original quotient t_UV using FULL target-open preimage isomorphisms (U)

**Starting HEAD:** \`505d203d838cf45623cbd86189e409f5bf4deddc\`.
**Source commit:** \`30ee3c740b790ea5a439b59ede3701136b25b4a2\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedQuotientInjective.lean\`.

### Critical conceptual correction and actual mathematical producer

**Important correction to earlier roadmap wording:** A scheme morphism being a *local isomorphism on a cover of its SOURCE* does NOT imply open immersion: a nontrivial multi-sheeted étale covering is a counterexample. It would therefore be a mathematical error to apply source-Zariski-local closure of open immersions directly to iteration 48's cover. Mathlib correctly distinguishes \`IsLocalIso\` from \`IsOpenImmersion\`. The actual original norm-cover constructed here is stronger: it covers Q_U by the **FULL inverse images of target opens** \`t_{UV}^{-1}D_{Q_V}(N_\tau(v))\`, and on each entire preimage the SAME restricted target transition is an isomorphism onto the corresponding whole target basic open (iteration 45). This forces GLOBAL injectivity and rules out multiple sheets.

Iteration 49 supplies that missing global separation:
1. For actual quotient points y₁,y₂∈Q_U with t_UV(y₁)=t_UV(y₂), choose the explicit original norm witness v for y₁ supplied by iteration 48, satisfying D_BV(Nτ(v))⊆the actual source chart image. Both y₁ and y₂ therefore lie in the SAME full target-open preimage \`t_UV^{-1}D_QV(Nτ(v))\`.
2. Identify this actual open with the original \`D_QU(Nτ(r_{UV}^*v))\` by the iteration-37 literal preimage equality, and instantiate exactly the same \`t_n\` from iteration 38.
3. Iteration 45's original image-containment theorem gives an ACTUAL **scheme isomorphism** t_n on this entire preimage. Its underlying map is injective. Compose with the literal target open immersion and use the restricted original scheme map's factorization to conclude y₁=y₂.
4. \`complexFibreOriginalSymmetricQuotientTransition_injective\` is a source-level proof of the global underlying map injectivity of the same original \`t_UV:Q_U→Q_V\`. It is **not merely local injectivity**, and makes no assertion that local iso alone suffices.

**Status U, not compiled or kernel-checked.** The remaining global target open-immersion step must additionally produce openness of t_UV's underlying topological map and its stalk isomorphisms (or a correctly justified full-*target*-open localization/gluing criterion), and combine them with this proven candidate injectivity. The exact original family of preimage-isomorphism target opens should give these properties; do not assume an arbitrary source-open cover suffices.

### Remaining gaps after iteration 49

| ID | Exact first unresolved producer | Status |
|---|---|---|
| G-0 | Lean/kernel/axiom validation for original symmetric quotient sources 9–49 and all unchanged upstream dependencies | U |
| J-0 | Original first-jet value/derivative Cartier surjection | Narrow reported checked P, 74942d88 |
| I-0 | Actual original two-point cokernel filtration and projection identities | Narrow reported checked P, b5e3d276 |
| I-1 | Original product-ideal quotient identification, H¹/S6, determinant signs/norm comparison | M |
| S1c/S1d | Original affine product atlas and local finite invariant quotient | U 17–20 |
| S2a/S2b | Original nested invariant restriction and affine norm-localization cover | U 21–30 |
| S2b-C3/C4 | Cartesian original quotient principal-open and normalized ring-map attachment | U 31–34 |
| S2b-D1 | Original nested scheme quotient transitions and cocycles | U 35 |
| S2b-D2 local | Actual original source norm iso, equivariant localized fixed-ring comparison and target localized scheme iso | U 36–45 |
| S2b-D2 quotient covering | q_U integral lying over, stable norm witnesses and full-preimage quotient source cover by target norm basic opens | U 46–48 |
| **S2b-D2 global injective** | Injectivity of same original t_UV on ALL underlying scheme points from full-preimage local isomorphisms, ruling out multiple sheets | **U iteration 49** |
| **S2b-D2 global open immersion** | **Show t_UV maps open sets to opens and all original stalk maps are isomorphisms, using the full-preimage target norm-basic iso family; combine with global injectivity to prove \`IsOpenImmersion t_UV\`.** | **M — first next leaf** |
| S2b-D3 | Mixed U,V quotient transition overlap isos and strict cocycles; effective scheme/sheaf gluing | M |
| S2c | Original separated global Sym²(X_C), quotient categorical property and diagonal ramification | M |
| S3/S4 | Descend actual original degree-two finite-flat D and Cartier ideal to universal divisor | M |
| M1–M4 | Original global smooth Green O(p), canonical Bergman/Hodge measure, theta/metric insertion | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Haar/height/Hodge/component intersection positivity | M |
| N1/N2 | Actual Mumford/Noether global section, elliptic η/δ/Quillen constants | M |
| Z1–Z4 | Original divisor/H⁰/unit lattice, Green class pole and cover geometry | M |
| D1–D3 | Faltings 2021 semistable/plumbing original moving Green, period and δ | M |

**Next bisection:** use a correct local full-target-open statement: whenever \`f:X→Y\` has a family W_i⊆Y with \`⨆f^{-1}W_i=⊤\` and the ACTUAL restrictions \`f∣_W_i:f^{-1}W_i→W_i\` are isomorphisms, then f is an open immersion into the union of the W_i. Prove that statement directly from the scheme topology and stalk maps (or pinned effective target-open gluing) and attach it to the iteration-48 indexed norm cover and iteration-45 exact local iso. In particular, avoid the false inference \`IsLocalIso f ⇒ IsOpenImmersion f\` without global injectivity and topological openness.

**Acceptance:** source+ledger committed to the same existing Faltings branch. No Lean/Lake/CI/kernel checks; no Parshin edits.


## Iteration 50 — ORIGINAL nested quotient transition has an EXACT Zariski-open image (U)

**Starting HEAD:** \`37f2317d11a95532f600364c42bf571c92772290\`.
**Source commit:** \`819f7043ab9930929f8d0a7e5ed5134cf9d7b679\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedQuotientOpenImage.lean\`.

### Backward bisection and direct original geometric amendment

Iteration 49 source-proves the genuine quotient transition t_UV:Q_U→Q_V injective on underlying scheme points using full-preimage norm-open ISOMORPHISMS, ruling out the multivalued-sheet obstruction. The next global property is that **its literal image in Q_V is a Zariski open**, not simply that its inverse-image norm opens cover Q_U.

Let O=range(r_UV)⊆B_V be the ACTUAL original nested ordered-product source image. Iterations 46–47 provide the true original quotient q_V:B_V→Q_V *surjective on all scheme points* by integral lying-over and the real norm-witnessed source-open cover of O. This iteration exploits these original mathematical producers to prove the IMAGE, without relying on an unwarranted local-on-source open-immersion theorem.

1. Fix an ACTUAL original regular section v∈Γ(B_V,O) for which the true original D_BV(NτV(v))⊆O. For any point y∈D_QV(NτV(v)) in the ACTUAL quotient Spec S_V, use the original q_V lying-over theorem to lift it to x∈B_V. The genuine q_V norm-basic preimage equality forces x∈D_BV(NτV(v))⊆O, so it lifts through the original r_UV to z∈B_U. The literal original q/r/t commuting square gives t_UV(q_U z)=q_V(r_UV z)=y. Hence the **entire target quotient basic open** lies in range(t_UV), not merely some subset of source values.
2. Define the actual Zariski open in Q_V as
\[
 \mathcal W_{UV}:=\bigvee_{\substack{v\in\Gamma(B_V,\mathcal O)\\
       D_{B_V}(N_{\tau_V}(v))\subseteq O}}
       D_{Q_V}(N_{\tau_V}(v)).
\]
Every member lies in the TRUE image range(t_UV) by step 1.
3. Conversely, for any y=t_UV(x) with x∈Q_U, iteration 48's genuine quotient norm-witness theorem furnishes some v satisfying the ORIGINAL source-image condition with t_UV(x)∈D_QV(NτV(v)). Thus y∈\(\mathcal W_{UV}\).
4. The source-level theorem \`complexFibreOriginalSymmetricQuotientTransition_range_eq_open\` concludes the exact underlying SCHEME-POINT IMAGE
\[
       \boxed{\operatorname{range}(t_{UV})=\mathcal W_{UV}.}
\]
In particular the source candidate expresses range(t_UV) as the carrier of a genuine Zariski open, not an arbitrary image subset. The proof uses true original scheme maps, all prime points, and the actual algebra of invariant functions, not set-theoretic complex-point approximations.

**Validation U only.** This does not automatically certify \`IsOpenImmersion t_UV\`: source-level injectivity and Zariski-openness of the TOTAL image are still weaker than an open embedding of **every source open**, and the original stalk maps must be compared. However the strong full-target-preimage norm-basic isomorphisms of iteration 45 supply the local equivalences that should establish both openness of the map and the local ringed-space comparison. Finish that correctly; do not assert the mathematically false implication \`IsLocalIso→IsOpenImmersion\`.

### Remaining gaps after iteration 50

| ID | Exact remaining original producer | State |
|---|---|---|
| G-0 | No source-bound Lean/kernel/axiom certification for any iteration 9–50 symmetric quotient code; inherited dependencies also require check | U |
| J-0 | First-jet original Cartier generator surjectivity, commit 74942d88 | Narrow reported checked P |
| I-0 | Original complex point double insertion cokernel short exactness/projection squares, b5e3d276 | Narrow reported checked P |
| I-1 | Genuine geometric product-ideal double-point quotient, original H¹/derived insertion and determinant sign/norm | M |
| S1c/S1d | Actual original affine pair atlas and local finite invariant q_U | U 17–20 |
| S2a/S2b | True fixed ring restrictions and cocycles, stable affine norm-basic cover and original localization | U 21–30 |
| S2b-C3/C4 | Original cartesian q_U norm-open, target Spec-normalization and Γ-sheaf normalized ring-map equality | U 31–34 |
| S2b-D1 | Real nested quotient target transition and exact q/r/t squares | U 35 |
| S2b-D2 local | Genuine original norm-source iso and equivariant fixed-ring normalized target local scheme iso | U 36–45 |
| S2b-D2 cover | True local q_U lying over and norm witnesses; target inverse-image cover | U 46–48 |
| S2b-D2 global injectivity | Actual t_UV globally injective on all scheme points by full target-preimage isos | U 49 |
| **S2b-D2 global image open** | Actual image range(t_UV) equals the genuine target Zariski open \(\mathcal W_{UV}\) composed of norm-principal opens satisfying the original source containment | **U iteration 50** |
| **S2b-D2 full open immersion** | **Prove t_UV is OPEN ON ALL source opens, not just its whole image, and has original stalk maps isomorphisms; combine with injectivity and the exact image open to obtain real \`IsOpenImmersion t_UV\` using the full target-preimage local isos.** | **M — first remaining leaf** |
| S2b-D3 | Mixed actual original U,V quotient overlap isomorphisms/triple descent and effective gluing | M |
| S2c | Global separated original Sym²(X_C), categorical/geometric quotient and true diagonal ramification | M |
| S3/S4 | Descend actual original finite-flat universal D with Cartier ideal/effective divisor | M |
| M1–M4 | Original smooth global Green O(p), genus-normalized Bergman area, theta/metric insertion | M |
| R1–R4 | True original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Genuine Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Same-section Mumford/Noether and elliptic eta/δ/Quillen constants | M |
| Z1–Z4 | Actual divisor/H⁰/unit, class zeta pole and covers | M |
| D1–D3 | Original 2021 semistable plumbing, moving Green/period/δ | M |

**Next bisection:** use the *entire full-target-preimage* norm principal atlas rather than mere source-local isomorphisms: show t_UV is an open map because each original source open's image is the union of its open images inside the individual target norm-basic opens via the actual isomorphism t_n. At every source point, compare the TRUE original stalk map t_UV.stalkMap with that of t_n (which is an iso) using pinned restriction/relative-stalk naturality. Combine openness, global injectivity (iteration 49) and stalk-isomorphism to prove the original t_UV open immersion. Only then glue mixed U,V quotient chart overlaps.

**Acceptance:** source+separate gap note committed on existing branch; no new branch, Parshin edits, Lean/Lake/CI/kernel acceptance.


### Post-iteration-50 repository and static integration audit — NOT Lean certification

**Snapshot before audit note:** \`0408c457e8fef812cd1b353ddcb049e5a1573d23\`.

- This round (iterations 42–50) adds **nine** original-symmetric Lean modules, **24 named declarations**, and a separate, consecutively numbered gap table following **each** iteration. The prior base was \`b5e3d276e40cbb31a5e026230c6fe97e72eb80c3\`, which contains the separate focused-checked original complex-point insertion filtration.
- A fresh branch-tree/source-text scan found every direct internal \`RequestProject.*\` import in these nine new files present, no dependency cycles among the nine, no standalone \`sorry\`, \`admit\`, or \`axiom\` tokens, matched block comment delimiters, and all nine expected namespace closures. This is a **source hygiene inspection only**, not a parser/elaborator/tactic/kernel/axiom verification. No Lean, Lake or CI job was run. All nine modules retain status **U**.
- The cumulative ledger now contains consecutive iteration entries 9–50 inclusive, with no skipped iteration numbers. The latest mathematical frontier is **S2b-D2 global full open immersion**, not a certified global Sym² quotient. In particular, iteration 49 corrects the *mathematically invalid* shortcut "source-locally an isomorphism ⇒ open immersion", and iteration 50 computes the EXACT open image via genuine original lying-over and invariant norm neighborhoods. The local structure-sheaf/stalk and openness on every source open remain to be proved.
- The separately reported focused-checked \`ComplexFibreOriginalPointInsertionFiltration\` and \`ComplexFibreOriginalFirstJetSurjection\` endpoints retain their narrow acceptance boundaries. Neither report checks the true product-ideal double-point sheaf comparison, H¹/derived model, graded determinant, original metric, arithmetic RR or Faltings 2021 family.

**Next first proof leaf:** apply a correctly justified full-*target*-open gluing or local ringed-space criterion to the SAME \`t_{UV}:Q_U→Q_V\`. It already has source-level candidate global injectivity (iteration 49), an exact original Zariski-open image (iteration 50), and a family of whole-preimage scheme isomorphisms over target norm-principal basic opens covering its source (iteration 45 + iteration 48). Prove it maps EVERY source open to a target open and induces an iso on EVERY stalk; only then conclude \`IsOpenImmersion t_{UV}\`. After that construct genuine mixed U,V quotient overlaps through actual intersection T=U∩V and effective scheme/sheaf gluing. This must not be marked P until source-bound compilation/kernel checks.


## Iteration 51 — genuine original nested invariant quotient transition is an OPEN IMMERSION (U)

**Starting branch snapshot:** \`846b51e3ad0cd30fa66b573e8f54d5e92525a37a\` (other contributors have already published iterations 44–50).
**Source commit:** \`0033dcdde8a1225f7e6ab6f87fb5e2878f02c2af\`.
**New source module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedQuotientOpenImmersion.lean\`.

### Backward bisection and concrete original-geometry amendment

The first missing S2b-D2 leaf in iteration 50 was **full open immersion of the ORIGINAL nested quotient transition** \`t_{UV}:Q_U→Q_V\`, for U⊆V true original affine curve opens. The prior work correctly refused the invalid implication "source-locally isomorphic implies open immersion" because a many-sheeted étale cover is locally an isomorphism but not globally injective.

The pinned Mathlib4 commit \`8f9d9cff6bd728b17a24e163c9402775d9e6a365\` includes
\`IsOpenImmersion.of_forall_source_exists\` in \`Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion\` with hypotheses:
- **global injectivity** of the map on its underlying scheme points;
- every original source point belongs to the range of a **genuine open immersion** \`i:W→Q_U\` for which the full composite \`i≫t_{UV}\` is an open immersion.

Earlier iterations supply EXACTLY these ingredients without new geometric assumptions:
1. **Iteration 49** sources \`Function.Injective t_{UV}\` by using *entire target-principal-preimage isomorphisms*, not unrelated local charts.
2. **Iteration 48** sources for every \`y∈Q_U\` an original global section v on B_V with the true swap-invariant norm \`n=Nτ_V(v)\`, with \`y∈t_{UV}^{-1}(D_{Q_V}(n))\` and \`D_{B_V}(n)⊆image(r_{UV})\`.
3. **Iteration 37** proves the inverse image is the ACTUAL norm-basic open \`W_U=D_{Q_U}(ρn)\`.
4. **Iteration 45** proves the restricted target quotient map \`t_n:W_U.toScheme→D_{Q_V}(n).toScheme\` is an **isomorphism of the true schemes**, under the SAME containment condition from step 2.
5. **Iteration 38** proves the same morphism satisfies \`t_n≫D_{Q_V}(n).ι=W_U.ι≫t_{UV}\`. Hence the source-open composite \`W_U.ι≫t_{UV}\` is an actual open immersion because it equals the isomorphism \`t_n\` followed by the genuine target open immersion \`D_{Q_V}(n).ι\`.

The new theorem
\`complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion\`
applies the pinned local-to-global criterion to these concrete previously built original schemes. This supplies the FIRST source-level candidate of the genuine full \`IsOpenImmersion t_{UV}\`, not merely its open image or stalkwise partial data. Its result remains **U**, not independently elaborated or kernel-certified.

### Remaining gaps after iteration 51

| ID | First genuine unproved producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/standard-axiom audits for original symmetric quotient modules 9–51 and original universal D | U, not compiled |
| J-0 | Original first-jet value/derivative and actual Cartier generator surjectivity | Reported focused-checked P, \`74942d88\` |
| I-0 | Original complex-point cokernel filtration short exactness and two projections | Reported focused-checked P, \`b5e3d276\` |
| I-1 | Product-ideal double-point sheaf, derived H¹/S6/Čech and determinant metric/graded signs | M |
| S1c/S1d | Genuine original common-affine pair atlas and finite local q_U | U 17–20 |
| S2a/S2b | Nested original invariant-ring maps/triples, affine overlaps, norm-principal localization and open covers | U 21–30 |
| S2b-C3/C4 | Genuine cartesian q_U norm-open, target Spec localization, actual original geometric/sheaf ring-map agreement | U 31–34 |
| S2b-D1 | True nested quotient target transition and triple q/r/t scheme squares | U 35 |
| S2b-D2 | Norm localizations, original isomorphisms, fixed-ring sheaf comparison, global injectivity and exact open image | U 36–50 |
| **S2b-D2 full openness** | TRUE original \`t_{UV}:Q_U→Q_V\` satisfies \`IsOpenImmersion\` by global injectivity + whole-preimage norm-open isomorphisms and pinned source-cover criterion | **U source iteration 51** |
| **S2b-D3 overlap identification** | **For arbitrary affine original U,V, T=U∩V affine; identify literal open image of Q_T→Q_U and Q_T→Q_V, construct genuine overlap scheme \`Q_U ×_{?} Q_V\` / transition isomorphisms and verify triple maps on actual scheme opens.** | **M — next first mathematical leaf** |
| S2c | Actual effective gluing to separated global \`Sym²(X_ℂ)\`, quotient universal/coequalizer property and branch diagonal ramification | M |
| S3/S4 | True universal finite-flat ordered double D and Cartier ideal descend to Sym² with universal effective degree-two property | M |
| M1–M4 | Original global smooth Green O(p), Bergman/Hodge area and theta/metric insertion comparison | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Actual Haar/height/Hodge/vertical intersection/positivity | M |
| N1/N2 | Original global Mumford/Noether and elliptic Quillen/eta/delta | M |
| Z1–Z4 | Genuine divisor/H⁰/unit zeta and class pole/cover geometry | M |
| D1–D3 | Faltings 2021 genuine moving semistable plumbing/Green/period/δ | M |

**Next bisection:** construct the ACTUAL original open intersection chart T=U∩V (previous iteration 23), and its two true open immersions \`Q_T→Q_U\`, \`Q_T→Q_V\` (iteration 51). Prove both scheme transition maps inherit the earlier triple cocycles and that the original ordered-product inclusions agree on overlaps. Then assemble the true overlap isomorphisms and full descent data without inventing a pre-existing global Sym² as a target.

**Acceptance:** source and separate gap register committed on existing branch, no Lean/Lake/CI/compiler/kernel/axiom run for this new result. The historical checked first-jet/insertion/Cartier checkpoints retain their separately reported narrow scope.


## Iteration 52 — genuine pairwise quotient overlap opens and scheme isomorphism for arbitrary original U,V (U)

**Starting head:** \`1f27fcdcb28f88f1ff3858c651ad663171d6b4e1\`.
**New source commit:** \`f393cc8e61a137fd1d407a0a45f21ffd5f178025\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientOverlap.lean\`.

### Exact geometric bisection and amendment

After iteration 51, the original quotient target transition \`t_{TU}:Q_T→Q_U\` is a genuine **open immersion at source level** for EVERY inclusion T⊆U of actual complex-curve affine opens. To descend two arbitrary curve affines U and V, no pairwise transition \`Q_U→Q_V\` generally exists, but their TRUE common intersection
\[
  T=U\cap V\qquad
  (T\text{ affine by original separatedness, iteration 23})
\]
produces two **actual** nested quotient open immersions
\[
 Q_T\xrightarrow{\ t_{TU}\ }Q_U,\qquad
 Q_T\xrightarrow{\ t_{TV}\ }Q_V,\quad
 Q_W=\operatorname{Spec}\Gamma(W\times_{\mathbf C}W,\mathcal O)^{\tau_W}.
\]
The new module constructs the literal Zariski image opens \`I_{TU}=image(t_{TU})\` and \`I_{TV}=image(t_{TV})\`. It uses pinned \`Scheme.Hom.isoOpensRange\` on the SAME original Q_T to construct an actual scheme isomorphism
\[
 I_{TU}.toScheme \;\xrightarrow{\;\sim\;}\; I_{TV}.toScheme
\]
by \`(t_{TU}.isoOpensRange).symm ≪≫ (t_{TV}.isoOpensRange)\`, not a chosen point-set bijection or a symmetric-polynomial model. The new \`complexFibreOriginalSymmetricOverlapIso_right_fac\` confirms its map to Q_V factors through \`t_{TV}\`. It also proves both source squares
\[
 B_T\to B_U\to Q_U = B_T\to Q_T\to Q_U,\qquad
 B_T\to B_V\to Q_V = B_T\to Q_T\to Q_V
\]
as **actual original scheme-morphism equalities**. These are explicit pairwise quotient overlap data, not yet an effective global gluing object.

**Important:** the common open \`T\` is the true **intersection** U∩V; no false disjoint-open affine-curve assumption, universal quotient premise or invented overlying global Sym² is used. The proof is U, not compiled.

### Remaining gaps after iteration 52

| ID | Exact remaining original producer | Status |
|---|---|---|
| G-0 | Compile/elaborate/kernel/axiom-audit entire symmetric-quotient source 9–52 | U, not run |
| J-0, I-0 | Original first-jet and point-insertion two-cokernel filtration narrow endpoints, reported focused-checked | P limited to named endpoints |
| I-1 | Product-ideal length-two original quotient, derived H¹/Čech/S6/determinant and norm comparison | M |
| S1c/S1d | Actual original affine ordered-pair atlas and finite q_U | U 17–20 |
| S2a/S2b | Nested original restriction/glue, affine intersections, invariant norm localization and covers | U 21–30 |
| S2b-C3/C4 | Original cartesian quotient norm-open and normalized fixed-ring/sheaf localization | U 31–34 |
| S2b-D1/D2 | True nested quotient target transition, local iso, global injectivity, exact image and full open immersion | U 35–51 |
| **S2b-D3 pair overlap** | Actual arbitrary U,V quotient overlap opens, comparison isomorphism through true Q_(U∩V) and both ordered-source scheme squares | **U source iteration 52** |
| **S2b-D3 triple cocycle** | **For U,V,W, prove the pairwise overlap maps agree on the genuine common triple chart Q_(U∩V∩W), independently of choice/order of nesting; construct identity/inversion and actual scheme restriction equalities needed by a gluing datum** | **M — next first leaf** |
| S2c effective gluing | Construct the global scheme from these actual open immersions and pairwise/triple transition data; prove separatedness and original quotient property | M |
| S2c diagonal | Original branch/ramification on collision, local quadratic structure compared with actual universal finite flat double D | M |
| S3,S4 | Descend original finite-flat universal double D, Cartier ideal and degree-two universal family | M |
| M1–M4 | True smooth normalized global Green O(p), Bergman area and metric insertion/theta descent | M |
| R1–R4 | Original arithmetic RR horizontal/vertical/infinite/principal | M |
| V1/H1 | Haar/height/Hodge/component intersection and effectivity/positivity | M |
| N1,N2 | Original Mumford/Noether/elliptic Quillen η/δ comparison | M |
| Z1–Z4 | Original divisor↔H⁰/unit and class zeta pole/cover geometry | M |
| D1–D3 | Faltings 2021 actual semistable plumbing and moving Green/period/δ | M |

**Next bisection:** for three actual original curve affines U,V,W, let R=(U∩V)∩W, also affine by separatedness. Build source-level strict restriction maps \`Q_R→Q_T\` for T=U∩V, U∩W and V∩W, and compare their composites to Q_U,Q_V,Q_W by the already proved STRICT nested transition cocycle. Use these to verify the real pairwise overlap maps satisfy the triple cocycle on the original Q_R open image. Then assemble an effective Scheme.glueData with the real source/target open immersions.

**Acceptance:** source+separate gap ledger committed on same existing branch, no Lean/Lake/CI/kernel proof check, no Parshin edits.


## Iteration 53 — strict original common triple-affine quotient transition coherence (U)

**Starting HEAD:** \`4b0734b3261b5740ff7f7eb8b103cc8954a31312\`.
**New source commit:** \`fed9adc1ea196a742b1f0f9dfc4cb9362a200a86\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientTripleRefinement.lean\`.

### Backward bisection and actual amendment

The iteration-52 pairwise quotient comparison \`Q_{U∩V}≅image(Q_{U∩V}→Q_U)\` and likewise for Q_V does **not** establish a global cocycle among *three different* original affine U,V,W. The first missing predecessor is a **SINGLE REAL ORIGINAL COMMON REFINEMENT**
\[
  R=(U\cap V)\cap W
\]
(which is affine by the true separatedness of the original complex curve) and exact agreement of all six genuine nested quotient transition paths:
\[
\begin{aligned}
Q_R&\to Q_{U\cap V}\to Q_U,&Q_R&\to Q_{U\cap W}\to Q_U,\\
Q_R&\to Q_{U\cap V}\to Q_V,&Q_R&\to Q_{V\cap W}\to Q_V,\\
Q_R&\to Q_{U\cap W}\to Q_W,&Q_R&\to Q_{V\cap W}\to Q_W .
\end{aligned}
\]
The new source constructs R explicitly as the true original affine intersection, gives actual inclusions R⊆U∩V, R⊆U∩W, R⊆V∩W and R⊆U,V,W, then proves six **scheme-morphism equalities** identifying the corresponding composites with the direct true \`Q_R→Q_U,Q_V,Q_W\`. Each proof invokes the already built strict original nested quotient transition \`complexFibreOriginalSymmetricQuotientTransition_comp\` (iteration 35) on actual schemes and actual invariant section rings, not a stipulated gluing parameter or abstract fibrewise point identification.

This is a substantial **common-refinement triple coherence** producer. The still-missing final \`GlueData'.cocycle\` must identify the *restricted overlap domains of the three quotient schemes* and the compositions of the pairwise \`isoOpensRange\` transition isomorphisms. Those domains have not been claimed equal merely because all six source maps agree after restriction to Q_R. The source remains U, uncompiled.

### Remaining gaps after iteration 53

| ID | First original mathematical producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certification of the symmetric quotient source chain 9–53 | U |
| J-0, I-0 | Narrow original first-jet and point insertion cokernel filtration | Reported checked P only for exact endpoints |
| I-1 | True product-ideal collision/length-two quotient, derived H¹/S6/Čech and determinant/metric insertion | M |
| S1c/S1d | Real original common-affine product atlas and finite q_U | U 17–20 |
| S2a/S2b | Original nested invariant restriction, affine intersections and norm-stable sheaf localizations | U 21–30 |
| S2b-C3/C4 | Original q_U cartesian norm-open and exact sheaf/local geometric ring-map agreement | U 31–34 |
| S2b-D1/D2 | Genuine nested quotient transition, localized isomorphisms, global injectivity/open image and **full open immersion** | U 35–51 |
| S2b-D3 pair | Actual quotient overlap opens and scheme comparison via Q_(U∩V), original ordered source squares | U 52 |
| **S2b-D3 triple refinement** | All six original Q_R→Q_T→Q_{U,V,W} paths agree as genuine scheme morphisms | **U iteration 53** |
| **S2b-D3 triple overlap** | **Show the *domains* of the three pairwise transition isomorphisms restrict to the same original Q_R open images, and the resulting literal transition maps satisfy identity, inversion and triple cocycle on that actual scheme open.** | **M — first next leaf** |
| S2c effective scheme gluing | Assemble actual scheme \`Sym² X_C\` with true target quotient maps and separatedness | M |
| S2c quotient universal/diagonal | Prove categorical quotient universality, original diagonal ramification and correct universal divisor collision scheme | M |
| S3/S4 | Descend original finite-flat double D and Cartier ideal, prove universal effective degree-two divisor | M |
| M1–M4 | Original global smooth Green O(p), normalized Bergman and metric/theta insertion descent | M |
| R1–R4 | True arithmetic RR horizontal/vertical/infinity/principal increments | M |
| V1/H1 | Original Haar/height/Hodge/component intersection/positivity | M |
| N1/N2 | Original Mumford/Noether and elliptic η/δ/Quillen comparison | M |
| Z1–Z4 | Original divisor/H⁰/unit zeta and class pole/cover geometry | M |
| D1–D3 | Faltings 2021 semistable family moving Green/period/δ | M |

**Next bisection:** begin with pinned Mathlib \`AlgebraicGeometry.Gluing\` /\`Scheme.GlueData\` definitions, not an ad hoc equality of pullbacks. Identify the exact pairwise open overlaps \`Q_T→Q_U,Q_V\`, prove the inverse and identity transitions and the triple cocycle after restriction to the actual common triple Q_R. Then feed them to the genuine scheme gluing constructor. Global separatedness and universal quotient properties remain separate obligations.

**Acceptance:** source+gap update committed on existing Faltings branch only. No Lean/Lake/CI/kernel proof check; no new branch or Parshin edits.


## Iteration 54 — saturation of ACTUAL original quotient image by the genuine ordered-source open (U)

**Starting HEAD:** \`b0dfc2c1dd072636355fb77e6fc7695fd6f6f561\`.
**New source commit:** \`fcd2b6e9fd79471dabe6565fb43a332dbabdf0d3\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricNestedImageSaturation.lean\`.

### Backward bisection and source amendment

The pairwise quotient overlap datum from iteration 52 and the strict triple refinement from iteration 53 cannot be fed into an effective gluing theorem without showing the **intersection of quotient chart images corresponds to the actual intersection of the original curve charts**. A subtle mathematical issue is that quotient-image intersection need not be the image of an arbitrary source intersection unless those source opens are **saturated for the quotient**.

Here saturation is proved from ACTUAL already constructed original geometry, not assumed. For any original nested affine U⊆V let \`r_{UV}:B_U→B_V\` and \`t_{UV}:Q_U→Q_V\` be the genuine original source and finite-invariant-target open immersions, and \`q_V:B_V→Q_V\` the actual quotient chart morphism. The original quotient image open \`I_{UV}\` was constructed in iteration 50 as the union of true invariant norm-principal quotient opens \`D_{Q_V}(Nτ_V(v))\` whose full original inverse images \`D_{B_V}(Nτ_V(v))\` lie inside \`image(r_{UV})\`. The new source proves the genuine scheme-open equality
\[
    q_V^{-1}(I_{UV})=\operatorname{image}(r_{UV})\subseteq B_V.
\]

The forward direction uses the original exact \`q_V^{-1}D_{Q_V}(Nτ(v))=D_{B_V}(Nτ(v))\` (iteration 31) and the literal containment indexed by the original norm witness; the reverse direction lifts a given source point along the genuine open immersion \`r_{UV}\`, applies the ACTUAL scheme equality \`r_{UV}≫q_V=q_U≫t_{UV}\` (iteration 35) and the exact quotient image equality \`range(t_{UV})=I_{UV}\` (iteration 50). The result holds for all underlying scheme points and the full nilpotent-sheaf-defined principal opens, not merely selected complex points.

**This is a source-level candidate**, with no Lean/Lake/kernel/axiom receipt. It does not by itself establish any image-intersection equality or completed global gluing.

### Remaining gaps after iteration 54

| ID | Exact missing original producer | Status |
|---|---|---|
| G-0 | Lean/parser/elaborator/kernel/axiom validation of original symmetric-quotient candidates 9–54 | U |
| J-0/I-0 | Narrow original first-jet and point-insertion cokernel filtration endpoints | Reported focused-checked P only for named endpoints |
| I-1 | Actual geometric product-ideal length-two cokernel, supported H¹/Čech/S6 and determinant norm | M |
| S1c/S1d | Original affine pair atlas and real finite local q_U | U 17–20 |
| S2a/S2b | Original ring restriction/cocycles, fixed localization and norm-stable affine-cover machinery | U 21–30 |
| S2b-C3/C4 | Cartesian principal quotient opens, normalized Spec localization and exact original localized ring-map comparison | U 31–34 |
| S2b-D1/D2 | Nested original quotient transitions, local/target iso, global injectivity/image/open immersion | U 35–51 |
| S2b-D3 | Pairwise original quotient overlap maps/isos and strict common-triple original refinement | U 52–53 |
| **S2b-D3 saturated images** | \`q_V^{-1}(image(t_{UV}))=image(r_{UV})\` as equality of ACTUAL original scheme opens | **U iteration 54** |
| **S2b-D3 image intersections** | **For U,V⊆W, prove \`image(Q_{U∩V}→Q_W)=image(Q_U→Q_W)∩image(Q_V→Q_W)\` as actual scheme Zariski opens, using q_W-surjectivity and the just-proved saturation.** | **M — first next leaf** |
| S2c effective gluing | Build original quotient diagram over all affine opens, prove locally-directed compatibility and construct colimit/global Sym² as a real scheme with open chart maps | M |
| S2c separated/universality/diagonal | Original separated global quotient, categorical coequalizer and actual diagonal collision/branch normalization | M |
| S3/S4 | Descend genuine original finite-flat universal D and Cartier ideal as universal effective degree-two divisor | M |
| M1–M4 | Smooth global original Green O(p), Bergman normalization and metric/theta insertion | M |
| R1–R4 | Horizontal/vertical/infinite/principal actual arithmetic RR | M |
| V1/H1 | Haar/height/Hodge/vertical intersection/effectivity positivity | M |
| N1/N2 | Original Mumford/Noether and elliptic Quillen/η/δ | M |
| Z1–Z4 | Genuine divisor/H⁰/unit zeta and class pole/cover geometry | M |
| D1–D3 | Faltings 2021 real semistable family and moving Green/period/δ | M |

**Next bisection:** for actual affine U,V⊆W, use the real original ordered pair open locus \`W_U∩W_V=W_{U∩V}\` proved in iteration 23, and the real image equality for the nested source immersions from iteration 36 to deduce their original source intersection inside B_W. Pullback the three corresponding **quotient** image opens along actual surjective \`q_W\`, apply the saturation theorem and original source intersection, and use surjectivity to conclude exact quotient image intersection. That proves the pairwise-overlap compatibility needed by Mathlib's \`IsLocallyDirected\` colimit gluing.

**Acceptance:** source+updated gap list committed directly to existing Faltings branch; no Lean/Lake/CI/kernel certification.


## Iteration 55 — exact intersections of the original invariant quotient-chart images inside any common Q_W (U)

**Starting HEAD:** \`465cc0e166eecab4aa722fd63c0a44c8b304fe92\`.
**New source commit:** \`4f6121666f070b58bb70dafc532960d76a780e9c\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientImageIntersection.lean\`.

### Backward bisection and ACTUAL geometric source amendment

The missing original gluing condition from iteration 54 was the intersection of **quotient-target** opens for two different true original affine curve opens U,V inside an actual third W. It is invalid to infer this from a formal overlap isomorphism without proving the quotient image is saturated.

This iteration first re-expresses iteration-54 saturation in the EXACT open-immersion range notation of the actual maps:
\[
   q_W^{-1}\bigl(t_{AW}.opensRange\bigr)
       = r_{AW}.opensRange \qquad(A\subseteq W).
\]
Here \`r_{AW}:B_A→B_W\`, \`t_{AW}:Q_A→Q_W\`, \`q_W:B_W→Q_W\` are the already constructed genuine ORIGINAL morphisms with their true structure-sheaf rings. The auxiliary quotient-image iSup from iteration 50 is identified with \`t_{AW}.opensRange\` using the exact scheme-point range equality.

For arbitrary original affine U,V⊆W, let T=U∩V (affine by actual complex-curve separatedness, iteration 23). The new \`complexFibreOriginalSymmetricNestedSourceImages_inf\` proves
\[
   r_{TW}.opensRange
      =r_{UW}.opensRange\cap r_{VW}.opensRange
      \subset B_W
\]
as equality of true original **scheme Zariski opens**. Its proof uses the previously established real ordered-pair image formula \`range(r_{AW})=j_W^{-1}(W_A)\` and original \`W_T=W_U∩W_V\` on BOTH genuine projections; it is not a manufactured set-theoretic product point assertion.

Finally, because the actual original fixed-ring quotient \`q_W\` is surjective on ALL underlying prime-spectrum points by the true integral extension and lying-over producer, the three saturation equalities and source open intersection detect the equality of target opens:
\[
\boxed{
  t_{TW}.opensRange
   = t_{UW}.opensRange \cap t_{VW}.opensRange
   \quad\text{inside the original }Q_W.
}
\]
This is the first direct SOURCE-LEVEL theorem proving that the overlap of two original symmetric quotient chart images in a common chart is exactly the original affine intersection quotient. No global quotient, nonactual polynomial chart or characteristic-2/point-density shortcut enters.

### Remaining gaps after iteration 55

| ID | Exact missing original proof producer | Status |
|---|---|---|
| G-0 | Source-bound Lean compilation, kernel/axiom certification of all symmetric-quotient proof candidates 9–55 | U, unchecked |
| J-0/I-0 | Original first-jet and two-point short-exact insertion filtration narrow endpoints | Reported focused-checked P; downstream excluded |
| I-1 | Product-ideal double-point quotient, cohomology H¹/Čech/S6 and determinant signs/metric | M |
| S1c/S1d | Original affine ordered-pair atlas and finite invariant q_U | U 17–20 |
| S2a/S2b | Nested original invariant rings, affine curve intersections and norm-principal fixed localization | U 21–30 |
| S2b-C3/C4 | Original cartesian quotient norm-basic opens, normalized Spec localization, full sheaf/geometric map comparison | U 31–34 |
| S2b-D1/D2 | Nested quotient transition, local target iso and full open immersion | U 35–51 |
| S2b-D3 | Pairwise original quotient overlap isos, strict triple common refinement, and original quotient-image saturation | U 52–54 |
| **S2b-D3 full image intersection** | Actual \`image(Q_(U∩V)→Q_W)=image(Q_U→Q_W)∩image(Q_V→Q_W)\` for arbitrary U,V⊆W, proved through q_W saturation + source images + original surjectivity | **U iteration 55** |
| **S2c quotient diagram** | **Build the REAL functor indexed by original affine curve opens, mapping U to Q_U and inclusions to the already proved actual t_UV. Establish the locally-directed diagram condition using the exact image intersection equality (iteration 55), then form the true Scheme colimit with canonical open chart immersions.** | **M — next first leaf** |
| S2c global separatedness/quotient | Prove the glued scheme is separated and has the categorical quotient universal property, with actual original ordered source B→Sym² | M |
| S2c diagonal | Compare original branch diagonal to collision jet/quadratic ramification and universal length-two divisor | M |
| S3/S4 | Descend the actual ordered finite-flat double and its Cartier ideal, prove original universal effective degree-two divisor | M |
| M1–M4 | Global smooth original Green O(p), genus-normalized Bergman and theta/metric insertion | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Original Haar/height/Hodge/component intersection and positivity | M |
| N1/N2 | Original Mumford/Noether and elliptic Quillen/η/δ comparison | M |
| Z1–Z4 | Original divisor/H⁰/unit arithmetic class pole and covering geometry | M |
| D1–D3 | Faltings 2021 genuine moving semistable family/Green/period/δ | M |

**Next bisection:** use Mathlib's \`AlgebraicGeometry.Gluing\` locally directed open-immersion functor machinery, with the ACTUAL index category of original affine opens. The order structure is inclusion of opens; the existing nested quotient transition \`t_{UV}\` already has identity/triple compatibility (iteration 35) and \`IsOpenImmersion\` (iteration 51). The newly proved image-intersection \`t_{TW}.opensRange=t_{UW}.opensRange∩t_{VW}.opensRange\` is the decisive local-directedness predecessor. Construct a genuine functor Q and a matching original ordered-pair diagram B with natural q; do not call the colimit \`Sym²\` or assert separatedness/quotient universality until their actual proof gates are met.

**Acceptance:** source and gap ledger committed separately on existing Faltings branch, no Lean/Lake/CI/parser/kernel audit. Parshin untouched.


## Iteration 56 — genuine original affine-opens-indexed symmetric quotient Scheme functor (U)

**Starting HEAD:** \`949af85a81c425cb846ead5282180811453f886b\`.
**Source commit:** \`521362e7e8b83b013830717e3d1bedc0eed0c25b\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricQuotientDiagram.lean\`.

### Bisection and concrete functorial source amendment

The iteration-55 genuine image-intersection calculation provides the local geometric ingredient for gluing the actual original quotient charts, but a scheme colimit cannot be formed without specifying a **functor**, including identity and composition of all actual original nested maps. This iteration produces the missing object.

For the true category of *original complex-curve affine opens* \`(complexFibre C σ).affineOpens\` (morphisms are actual inclusions), define
\[
   Q(U)=\operatorname{Spec}\Gamma(U\times_{\mathbf C}U,\mathcal O)^{\tau_U},
\quad
   Q(U\subseteq V)=t_{UV}:Q_U\to Q_V
\]
using EXACTLY the earlier original sheaf invariant rings and scheme maps. The module first proves the **identity producer**: on original ordered pair schemes, \`B_U→B_U\` induced by the identity inclusion is the actual identity, using both original pullback projections and pinned \`Scheme.homOfLE_rfl\`. It descends this same identity to the original literal fixed section subalgebra \`S_U\`, then via the pinned \`Spec.map_inj\` to \`t_{UU}=id_{Q_U}\` as an actual scheme morphism. Composition comes from the previous strict original fixed-ring restriction triple theorem, not an assumed presheaf equivalence. These define the REAL original
\`complexFibreOriginalSymmetricQuotientDiagram : (complexFibre C σ).affineOpens ⥤ Scheme\`.
A final lemma transports iteration 51 to show **all arrows of this actual scheme diagram are open immersions**. This does NOT automatically provide a colimit or verify local directedness.

### Remaining gaps after iteration 56

| ID | First missing original geometric producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certificates for all symmetric quotient source candidates 9–56, including source functor | U, not compiled |
| J-0/I-0 | Exact first-jet and point-insertion-filtration narrow checked reports | Reported P for named endpoints only |
| I-1 | Actual double point product-ideal cokernel/length-two kernel, H¹/Cech/S6 and determinant/metric | M |
| S1c/S1d | Original affine pair atlas and finite q_U | U 17–20 |
| S2a/S2b | Original invariant restriction/cocycle, exact fixed localization and norm principal Zariski covers | U 21–30 |
| S2b-C3/C4 | Original cartesian norm quotient and normalized geometric/sheaf ring map | U 31–34 |
| S2b-D1/D2 | Original nested quotient local iso, global injectivity/image and full open immersion | U 35–51 |
| S2b-D3 | Arbitrary pair overlap, strict triple refinement, exact image saturation and quotient image intersection | U 52–55 |
| **S2c indexed functor** | TRUE scheme functor indexed by original affine curve opens, with real original Q_U, transition maps, identity/strict cocycle and arrowwise open immersions | **U iteration 56** |
| **S2c locally directed** | **Prove \`(Q ⋙ Scheme.forget).IsLocallyDirected\`: given Q_U,Q_V points with equal images in common Q_W, construct a point in Q_(U∩V) mapping to both, using the iteration-55 exact image intersection and injectivity of the true nested transition maps.** | **M — first next leaf** |
| S2c colimit | Construct genuine \`colimit Q : Scheme\`, canonical original affine chart open immersions and cover using pinned \`Scheme.IsLocallyDirected\` | M |
| S2c separated/quotient/diagonal | Original proper/separated quotient, categorical quotient map B→colimit, original branch diagonal/collision | M |
| S3/S4 | Descend original universal finite-flat double and Cartier ideal to global degree-two effective divisor | M |
| M1–M4 | Global smooth original Green O(p), Bergman/Hodge area, theta/determinant insertion | M |
| R1–R4 | Original arithmetic RR horizontal/vertical/infinity/principal increments | M |
| V1/H1 | Original Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Original Mumford/Noether, elliptic Quillen/η/δ comparison | M |
| Z1–Z4 | Original divisor/H⁰/unit arithmetic zeta and class pole/covering | M |
| D1–D3 | Faltings 2021 genuine moving semistable family/Green/period/δ | M |

**Next bisection:** use the pinned \`Functor.IsLocallyDirected.cond\` definition and actual iteration-55 source-based image intersection. For original affine U,V→W, let T=U∩V; if \`t_{UW}(x)=t_{VW}(y)\`, iteration 55 shows the common point is in \`image(t_{TW})\`, giving z∈Q_T. The previous strict nested transition cocycles and **global injectivity** of \`t_{UW},t_{VW}\` show its images in Q_U,Q_V are exactly x,y. This supplies the formal locally-directed instance. Then apply \`Scheme.IsLocallyDirected.isColimit\`/generic Scheme colimit API and avoid postulating the global quotient property before proving the actual q compatibility.

**Acceptance:** source and gap ledger separately committed directly to current Faltings branch, no new branch, no Parshin edits, no Lean/Lake/CI/kernel check.


## Iteration 57 — ACTUAL locally-directed symmetric quotient atlas and constructed global scheme colimit (U)

**Starting HEAD:** \`9b04d84212eb529d417ffce9442c47266f511ee3\`.
**Source commit:** \`1148b82b8ce0937092f8203a81c8dede1b614f3f\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricGluedScheme.lean\`.

### Backward bisection and source amendment

At iteration 56 the original quotient chart assignment U↦Q_U was constructed as a genuine Scheme functor \`Q\`, with every original nested transition map an open immersion, but no actual glued scheme existed. The critical missing hypothesis of Mathlib's locally directed colimit is not an arbitrary triple algebra identity: for original affines U,V⊆W and *two actual points* x∈Q_U,y∈Q_V with \`t_{UW}(x)=t_{VW}(y)\`, there must be a real point z of a common lower chart Q_T mapping to both.

The new source proves precisely this for \`(Q ⋙ Scheme.forget).IsLocallyDirected\`, taking the ACTUAL original curve affine \`T=U∩V\`:
1. The iteration-55 exact quotient Zariski image intersection in Q_W ensures the common image point lies in \`image(t_{TW})\`, giving z∈Q_T by a genuine scheme point lift.
2. The source-proved STRICT nested quotient cocycles \`t_{TW}=t_{UW}∘t_{TU}=t_{VW}∘t_{TV}\` (iteration 35) transport this z to both paths.
3. The source-proved **global injectivity** of actual t_UW,t_VW (iteration 49), not a false source-local-isomorphism shortcut, forces \`t_{TU}(z)=x\`, \`t_{TV}(z)=y\`.
4. This supplies the literal \`Functor.IsLocallyDirected.cond\` witness with actual original affine T, the genuine inclusion arrows T→U,T→V and the actual original quotient point z.

The pinned \`Mathlib.AlgebraicGeometry.Gluing\` directly constructs colimits of such diagrams: \`Scheme.IsLocallyDirected.isColimit\`, \`IsLocallyDirected.openCover\`, and the canonical open-immersion instances \`colimit.ι\`. The new source forms the **CONCRETE SCHEME**
\[
    \mathcal Q_{\mathrm{glued}}
       := \operatorname{colim}_{U\subseteq X_{\mathbf C},\,U\ \mathrm{affine}}
              \operatorname{Spec}\Gamma(U\times_{\mathbf C}U,\mathcal O)^{\tau_U}
\]
and defines each actual chart \`Q_U→𝒬_glued\` as the canonical colimit cocone arrow. It proves each such chart is a true **open immersion** and that these images jointly cover all underlying points of the new scheme. No supposed global Sym² representability or group quotient axiom is inserted into the construction.

**Critical acceptance boundary:** this is **U, uncompiled**. Existence of a scheme colimit with these chart maps is not yet the mathematical identification of \`𝒬_glued\` as the original genuine \`Sym² X_C\`: the actual global ordered-product quotient \`B=X_C×_ℂX_C→𝒬_glued\` and its categorical universal property, proper/separated structure, exact collision/branch diagonal, universal Cartier double divisor descent, determinant insertion and Green/Arakelov RR remain independent missing producers.

### Remaining gaps after iteration 57

| ID | First remaining original proof producer | State |
|---|---|---|
| G-0 | Source-bound Lean elaboration/kernel/axiom proof certification of original symmetric quotient chain 9–57 and new diagram/colimit | U, not run |
| J-0/I-0 | Narrow original Cartier first-jet and point insertion-filtration exactness | Reported checked P only for exact named endpoints |
| I-1 | True product-ideal length-two double fibre/H¹/Cech/S6 insertion, determinant sign/metric | M |
| S1c/S1d | Original affine common-neighborhood pair atlas and actual finite q_U | U 17–20 |
| S2a/S2b | Actual nested quotient invariant-ring maps, proper norm-basic localizations and chart coverings | U 21–30 |
| S2b-C3/C4 | Cartesian original principal quotient charts and true localized geometric/sheaf ring-map normalization | U 31–34 |
| S2b-D1/D2 | Genuine nested quotient transitions, local target iso, global injectivity/open range and full open immersion | U 35–51 |
| S2b-D3 | Pairwise overlap scheme isos, strict triple common refinement, exact saturated quotient image intersections | U 52–55 |
| S2c indexed functor | TRUE original affine-open Scheme quotient diagram with identity and strict nested transitions | U 56 |
| **S2c scheme gluing** | TRUE \`IsLocallyDirected\` for original quotient functor and **actual Scheme colimit with open-immersion charts and joint cover** | **U source iteration 57** |
| **S2c global ordered quotient map** | **Construct the *original* \`B=X_C×_ℂX_C→𝒬_glued\` from local actual q_U on the true source open cover W_U, prove independence on actual W_U∩W_V via the nested q/r/t squares and glued colimit cocycle.** | **M — next first leaf** |
| S2c universal quotient | Prove categorical quotient/coequalizer property, properness and separatedness, original diagonal ramification/collision | M |
| S3/S4 | Descend actual original finite-flat ordered double and Cartier ideal to universal effective divisor | M |
| M1–M4 | Global original smooth Green O(p), Bergman/Hodge area and metric/theta insertion | M |
| R1–R4 | Actual arithmetic RR horizontal/vertical/infinite/principal increments | M |
| V1/H1 | Original Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Mumford/Noether/Quillen/eta/delta comparisons | M |
| Z1–Z4 | Actual divisor/H⁰-unit zeta, class pole and coverings | M |
| D1–D3 | Faltings 2021 true semistable/plumbing moving Green/period/δ | M |

**Next bisection:** construct a second TRUE functor \`B(U)=U×_ℂU\` with actual nested original pair-chart open immersions, together with the natural transformation \`q:B→Q\` whose squares were already proved in iteration 35. Then use the original ordered-pair atlas \`W_U⊆B\` of iterations 17–19 and the same locally directed colimit machinery to identify \`colimit BDiagram≅B\` and derive the actual global morphism to \`𝒬_glued\`. Prove the map restricts to exactly \`q_U\` on every original affine source chart; do not infer universality or separateness from its mere existence.

**Acceptance:** new source and separate gap note committed on existing \`codex/faltings-branch\`; no Lean/Lake/CI/kernel check, no Parshin edit or new branch.


## Iteration 58 — original ordered-product Scheme diagram, natural quotient maps and actual ambient source cocone (U)

**Starting HEAD:** \`99d13355bd203def03a5016de9b20956282e2581\`.
**New source commit:** \`5432ab75188ebb1c85aa3adac663b01ce2a2d274\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricOrderedQuotientDiagram.lean\`.

### Backward bisection and source amendment

A genuine global scheme \`𝒬_glued=colimit Q\` from iteration 57 is not YET a quotient of the original ordered parameter scheme \`B=X_C×_ℂ X_C\). The missing **global source attachment** must use the SAME original \`B_U=U×_ℂU\`, \`q_U:B_U→Q_U\`, original ambient embeddings \`j_U:B_U→B\` and original nested restrictions \`r_UV:B_U→B_V\`, not a new diagram of abstract pairs.

This iteration constructs exactly these original diagram objects:

1. \`complexFibreOriginalOrderedPairDiagram : X_C.affineOpens ⥤ Scheme\` with \`obj U=B_U\` and \`map(U⊆V)=r_UV\`. Its identity proof is the real ordered pullback-morphism identity of iteration 56; its composition proof is the strict nested ORIGINAL scheme restriction law of iteration 22.
2. An explicit instance of \`IsOpenImmersion\` for every source diagram arrow, reusing iteration 36's genuine original source map theorem.
3. The **actual natural transformation** \`complexFibreOriginalOrderedQuotientNatTrans : BDiagram⟶QDiagram\` with components the TRUE original local finite invariant quotients \`q_U\`, whose naturality is EXACTLY the original scheme equation \`r_UV≫q_V=q_U≫t_UV\` sourced in iteration 35. This produces global compatibility data before any colimit.
4. The **actual ambient B cocone** \`complexFibreOriginalOrderedPairCocone\`, with component \`j_U:B_U→B\` and literal naturality \`r_UV≫j_V=j_U\` sourced in iteration 36. Each such j_U is a true scheme open immersion from iteration 19.

This is a concrete candidate for the necessary global map precursor; it does not yet assert that the source cocone is colimiting or that \`B\` is isomorphic to the source diagram colimit. Without that universal property, a natural transformation to Q alone does NOT produce a scheme map \`B→𝒬_glued\`. The next proof is precisely to certify the source cocone is colimiting using the REAL original cover by the j_U images, not to invent a global quotient map.

### Remaining gaps after iteration 58

| ID | First missing original producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom certification of original quotient source modules 9–58 | U |
| J-0/I-0 | Narrow original first jet and point insertion short exact cokernel-filtration checked reports | Reported P only for named endpoints |
| I-1 | True original product-ideal length-two quotient/H¹/Čech/S6/determinant and metric | M |
| S1c/S1d | Original affine pair cover and actual local finite q_U | U 17–20 |
| S2a/S2b | Original nested invariant restriction, fixed localization, norm-basic stable open covers | U 21–30 |
| S2b-C3/C4 | Original cartesian basic quotient and exact localized sheaf ring comparison | U 31–34 |
| S2b-D1/D2 | Original quotient nested maps, local/global iso and true full open immersion | U 35–51 |
| S2b-D3 | Pair/triple genuine overlap isomorphisms and quotient image saturation/intersections | U 52–55 |
| S2c quotient diagram/glued scheme | Original scheme functor \`Q\`, locally directed diagram and literal colimit with open chart cover | U 56–57 |
| **S2c ordered diagram** | Original \`B\` source diagram, actual nested q natural transformation, ambient source j cocone | **U source iteration 58** |
| **S2c source colimit identification** | **Show \`B\` is the actual colimit of BDiagram, by its genuine original j_U affine open cover and exact original B_U∩B_V source images; obtain canonical scheme isomorphism \`colimit BDiagram≅B\`.** | **M — next first leaf** |
| S2c global quotient morphism | Form actual \`B→𝒬_glued\` using source-colimit inverse + colimit of the SAME q natural transformation; prove its exact restriction to original q_U | M |
| S2c universal/diagonal | Prove global quotient universal property, separatedness and diagonal ramification/collision | M |
| S3/S4 | Descend genuine universal finite-flat ordered double and its Cartier ideal; recover universal degree-two divisor | M |
| M1–M4 | Smooth normalized global original Green O(p), Bergman/theta/insertion metrics | M |
| R1–R4 | True original arithmetic RR horizontal, vertical, infinity and principal classes | M |
| V1/H1 | Haar/height/Hodge/vertical intersection positivity | M |
| N1/N2 | Original Mumford/Noether, elliptic η/δ/Quillen | M |
| Z1–Z4 | Genuine divisor/H⁰/unit arithmetic zeta poles and covers | M |
| D1–D3 | Original 2021 semistable family/plumbing/moving Green/period/δ | M |

**Next bisection:** prove \`(BDiagram ⋙ Scheme.forget).IsLocallyDirected\` using the original source-image intersection lemma of iteration 55 and TRUE source injectivity. Then use pinned \`Scheme.IsLocallyDirected.isColimit\` to construct the source diagram colimit. Prove the induced map \`colimit BDiagram→B\` is an isomorphism from the actual covering by j_U, via the source cocone/universal property or a locally directed open-cover comparison. Then the original global q is the resulting map induced by the original source-to-quotient natural transformation.

**Acceptance:** source and separate updated gap list committed to existing Faltings branch, no Lean/Lake/CI/kernel verification or Parshin edits.


## Iteration 59 — actual original ordered-pair locally-directed Scheme colimit and canonical ambient B map (U)

**Starting HEAD:** \`d1cd8c7e44678df3fd1e4c7a34f7ae0a271d0d77\`.
**New source commit:** \`de981deac49d3571fd6bc813f6d5cf464bb7ef79\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalOrderedPairColimit.lean\`.

### Backward bisection and concrete source amendment

The original quotient colimit \`𝒬_glued=colimit Q\` and the compatible true local quotient maps \`q_U:B_U→Q_U\` do not yet give a morphism from the ORIGINAL ambient ordered parameter B without showing \`B=colimit BDiagram\`. The new source tackles the source part independently, using no quotient representability theorem.

For every genuine original affine U,V⊆W, iteration 55 already proves
\[
 image(B_{U\cap V}\to B_W)
   =image(B_U\to B_W)\cap image(B_V\to B_W)
\]
as a TRUE scheme open equality. The corresponding \`B_U→B_W\` are genuine open immersions and therefore injective on all underlying scheme points. Together with strict original triple restriction laws (iteration 22), this verifies the pinned \`Functor.IsLocallyDirected.cond\` for the actual \`BDiagram⋙Scheme.forget\`: points of B_U,B_V mapping equally into a third B_W lift to one real point of the original intersection B_(U∩V), whose two projections are exactly the given points.

Pinned \`Scheme.IsLocallyDirected\` then supplies the actual SCHEME colimit
\[
  \mathcal B_{\mathrm{glued}}
      :=\operatorname{colim}_{U\in X_{\mathbf C}.\mathrm{affineOpens}}
          \bigl(U\times_{\mathbf C}U\bigr)
\]
with the genuine canonical source-chart open immersions. The new source constructs the ACTUAL ambient map
\[
  \gamma:\mathcal B_{\mathrm{glued}}\to
      B=X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}
\]
by \`colimit.desc\` on the ORIGINAL j_U cocone from iteration 58, and proves the exact chart restriction equality \`colimit.ι_U≫γ=j_U\` for all true original U.

**Critical boundary:** proving \`γ\` is an **isomorphism of schemes** is still a separate gap. The original W_U open cover of B from iterations 17–19 strongly suggests it: the source colimit maps are jointly covering, the j_U are true opens and their overlap scheme is exactly the original B_(U∩V). But none of those alone is a kernel-checked inverse. This module does not yet construct the global original quotient morphism \`B→𝒬_glued\`, and does not claim symmetric-square quotient universality or global separatedness. Source remains U, uncompiled.

### Remaining gaps after iteration 59

| ID | Exact first mathematical producer | Status |
|---|---|---|
| G-0 | Elaborate/kernel/axiom check the original quotient candidate chain 9–59, including source/target colimits | U, no build |
| J-0/I-0 | Narrow reported checked original first-jet and insertion cokernel-filtered exactness | P only in their proven scopes |
| I-1 | Actual double-point length-two sheaf quotient, H¹/Čech/S6, determinant graded insertion and metrics | M |
| S1c/S1d | Original ordered affine pair atlas and true local finite q_U | U 17–20 |
| S2a/S2b | True original invariant localizations/norm principal coverings/overlaps | U 21–30 |
| S2b-C3/C4 | Cartesian original quotient principal opens and full normalized original sheaf coefficient comparisons | U 31–34 |
| S2b-D1/D2 | Genuine nested quotient local/global open-immersion transitions | U 35–51 |
| S2b-D3 | Actual pair/triple overlap, saturated quotient image intersection | U 52–55 |
| S2c target gluing | Actual locally-directed \`QDiagram\` and global scheme colimit \`𝒬_glued\` | U 56–57 |
| S2c source naturality | True original \`BDiagram\`, natural transformation q, ambient j cocone | U 58 |
| **S2c source colimit** | True locally-directed \`BDiagram\`, \`𝓑_glued=colimit BDiagram\`, its real source chart opens and canonical \`γ:𝓑_glued→B\` with \`γ∘ι_U=j_U\` | **U iteration 59** |
| **S2c source comparison** | **Prove \`γ\` is an actual SCHEME ISOMORPHISM using the j_U cover of B and equality of true source overlaps, not just surjectivity of γ.** | **M — next first leaf** |
| S2c global quotient map | Use γ⁻¹ and colimit of actual q natural transformation to construct \`B→𝒬_glued\`, prove all chart restrictions | M |
| S2c universal/diagonal | Prove global categorical quotient, separatedness, branch diagonal and collision | M |
| S3/S4 | Descend true universal finite-flat double and Cartier ideal | M |
| M1–M4 | Global smooth Green metric/Bergman/theta/insertion isometry | M |
| R1–R4 | Original arithmetic RR horizontal/vertical/infinity/principal | M |
| V1/H1 | Haar/height/Hodge/intersection/positivity | M |
| N1/N2 | Original Mumford/Noether/elliptic Quillen/η/δ | M |
| Z1–Z4 | Original divisor/H⁰/unit zeta pole/cover | M |
| D1–D3 | Faltings 2021 genuine semistable family and moving Green/period/δ | M |

**Next bisection:** first prove the real \`γ\` is injective on ALL scheme points by colimit locally-directed equality \`Scheme.IsLocallyDirected.ι_eq_ι_iff\` plus the original ambient j_U image/intersection equality. Prove γ surjective from the original W_U cover; then use its source-open local chart equations to prove it is a scheme open immersion (pinned \`IsOpenImmersion.of_forall_source_exists\`) and conclude it is a scheme isomorphism by surjectivity. Only then create the true global ordered quotient morphism.

**Acceptance:** separate code and gap update on current Faltings branch, no Lean/Lake/CI/kernel check, no new branch/Parshin edit.


## Iteration 60 — the original ordered-source diagram colimit is the ACTUAL ambient B as a scheme (U)

**Starting HEAD:** \`667776788e0eae9f518a871b869ebe9b6db2a25a\`.
**New source commit:** \`7fad5ac6d2e7a9a20e09c8ff3a7b08c293a0163f\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalOrderedPairColimitComparison.lean\`.

### Exact bisection and concrete source amendment

The central original global morphism cannot be constructed using the colimit of quotient charts without comparing the source colimit to the ACTUAL original base
\[
 B=X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}.
\]
Iteration 59 produced a locally directed source diagram and the original canonical map
\[
 \gamma:\mathcal B_{\mathrm{glued}}=\operatorname{colimit}_U (U\times_{\mathbf C}U)\to B
\]
whose restriction to each original source chart is EXACTLY its real open immersion \`j_U:B_U→B\`.

Iteration 60 supplies the missing isomorphism proof at source level via genuine Zariski open geometry:

1. The pinned \`Scheme.IsLocallyDirected.ι_jointly_surjective\` gives real representatives x_U,y_V for ANY two points of the source colimit.
2. If they have the SAME γ image in B, the original j_U and j_V images coincide. That point belongs to both genuine original ordered-pair opens W_U,W_V, hence by iteration 23 to \`W_{U∩V}\`.
3. Iteration 19 gives a REAL source point z in \`B_{U∩V}\` over this common point, using the actual \`range(j_T)=W_T\`. True original nested source scheme commutativity \`r_TU≫j_U=j_T=r_TV≫j_V\` and injectivity of the actual j_U,j_V establish \`r_TU(z)=x_U\` and \`r_TV(z)=y_V\`. The original source colimit cocone equations then identify the two starting colimit points. **Thus γ is globally injective on ALL scheme points**, not merely closed complex points.
4. Every source colimit point is represented by a true B_U chart, and the composite \`colimit.ι_U≫γ=j_U\` is a **true original open immersion**. Pinned \`IsOpenImmersion.of_forall_source_exists\` plus the just-proved global injectivity yields **γ is a scheme open immersion**, not only a topological embedding.
5. Iterations 17–19 prove the actual W_U cover ALL original B. The new \`γ\` is therefore globally surjective. Pinned \`isIso_of_isOpenImmersion_of_opensRange_eq_top\` finally yields the complete original **scheme isomorphism**
\[
    \mathcal B_{\mathrm{glued}}\;\xrightarrow{\ \sim\ }\;
      X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}.
\]
This proof is on the genuine original sheaf-defined scheme objects and uses real open immersions; it does not replace the original ordered product by a freely generated quadratic polynomial atlas.

**Boundary:** source-only U, no Lean parser/elaborator/kernel acceptance. It supplies the exact source identification needed by the next global quotient map, but the original global q, its universal quotient/coequalizer property, separatedness of the target, diagonal ramification and finite-flat universal D descent remain separate.

### Remaining gaps after iteration 60

| ID | First missing original producer | Status |
|---|---|---|
| G-0 | Full Lean elaboration/kernel/axiom certification of original symmetric quotient source candidates 9–60 | U, unchecked |
| J-0/I-0 | Narrow reported first-jet and original point-insertion cokernel filtration endpoints | P only for individually checked declarations |
| I-1 | Original product-ideal double-point quotient/H¹/Čech/S6/determinant signs and metric | M |
| S1c/S1d | Original affine curve pair atlas and finite local q_U | U 17–20 |
| S2a/S2b | Original nested invariant restriction and norm-principal fixed localization | U 21–30 |
| S2b-C3/C4 | Actual cartesian quotient principal norm chart and full normalized local invariant sheaf map | U 31–34 |
| S2b-D1/D2 | Genuine original nested quotient local/whole-preimage target iso, open image/injective/full open immersion | U 35–51 |
| S2b-D3 | Actual quotient overlap, strict triple refinement, image saturation and intersection | U 52–55 |
| S2c quotient scheme | Original quotient functor and locally directed scheme colimit with open-chart cover | U 56–57 |
| S2c source diagram | Actual ordered-product diagram, original local quotient natural transformation and ambient source cocone | U 58 |
| S2c source colimit | Locally directed original B diagram, source colimit and ambient map γ | U 59 |
| **S2c source iso** | SOURCE-LEVEL genuine scheme isomorphism \`γ:colimit BDiagram ≅ B=X_C×X_C\`, from original open cover/injectivity | **U iteration 60** |
| **S2c actual global quotient map** | **Use γ⁻¹ and the colimit map of the SAME original q natural transformation to construct \`q:B→𝒬_glued\`, prove strict \`j_U≫q=q_U≫ι_U\` for every original affine U.** | **M — next first leaf** |
| S2c global universal/separated/diagonal | Prove real categorical quotient/coequalizer, proper/separated target and exact collision/ramification | M |
| S3/S4 | Descend original finite-flat universal double and Cartier ideal to degree-two universal family | M |
| M1–M4 | Original normalized smooth Green/Bergman and determinant/theta metric insertion | M |
| R1–R4 | Original arithmetic RR horizontal/vertical/infinite/principal | M |
| V1/H1 | Original Haar/height/Hodge/vertical intersection positivity | M |
| N1/N2 | Mumford/Noether/elliptic Quillen η/δ | M |
| Z1–Z4 | Original divisor/H⁰/unit class zeta pole and covers | M |
| D1–D3 | Faltings 2021 true semistable plumbing/Green/period/δ | M |

**Next bisection:** use the exact original \`qNat:BDiagram⟶QDiagram\` of iteration 58 and the pinned categorical \`colimit.map\` to construct \`qColim:colimit BDiagram→colimit QDiagram\`. Compose with the inverse of γ from this iteration, yielding \`B→𝒬_glued\`. Use pinned \`colimit.ι_map\`/naturality to prove on EACH original B_U that the map agrees with the actual original q_U followed by the target quotient chart open immersion, and then prove global swap invariance using the original open cover. This step still does not supply categorical quotient universality or the effective Cartier double descent.

**Acceptance:** committed on original Faltings branch; source U with no Lean/Lake/CI/kernel verification; Parshin untouched.


## Iteration 61 — actual global original ordered-pair quotient morphism and exact local q_U normalization (U)

**Starting HEAD:** \`a0891ae97390429b4da55794a457975cd18c0e2c\`.
**New source commit:** \`b291d0a997a4ab7527dbf4afb84f725af6e78855\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricQuotient.lean\`.

### Backward bisection and actual source amendment

Iteration 60 constructed a concrete SCHEME ISOMORPHISM between the locally directed colimit of the TRUE ordered product affine charts and the original parameter scheme:
\[
 \gamma: \operatorname{colim}_U B_U \xrightarrow{\;\sim\;} B
 =X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}.
\]
Here B_U=U×_ℂU, indexed by original genuine complex-curve affine opens U. Iteration 58 already constructed the exact **NATURAL TRANSFORMATION** of existing actual geometric quotient maps \`q_U:B_U→Q_U\` between the original ordered-source and invariant-quotient functors, with \`Q_U=Spec Γ(B_U)^{τ_U}\`; iteration 57 built \`𝒬_glued=colimit Q\` as a concrete Scheme covered by the true local quotient open charts.

This iteration applies the PINNED categorical \`colimit.map\` to the ACTUAL \`complexFibreOriginalOrderedQuotientNatTrans\`, obtaining a real scheme morphism \`q_colim:colim B→colim Q\`. Precomposing with the inverse of the SAME genuine \`γ\` yields the requested **original global scheme morphism**
\[
   q:B=X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}
     \xrightarrow{\;\gamma^{-1}\;}\operatorname{colim} B_U
     \xrightarrow{\ \operatorname{colimit.map}(qNat)\ }\mathcal Q_{\mathrm{glued}}.
\]
Crucially, this module proves the literal *scheme-morphism* chart restriction equality for **every** actual affine curve open U:
\[
       j_U\gg q=q_U\gg\iota_U:
       B_U\longrightarrow\mathcal Q_{\mathrm{glued}},
\]
where j_U is the ORIGINAL source open immersion, q_U the SAME actual finite affine local invariant map, and ι_U the true scheme colimit target open immersion. The proof uses \`colimit.ι_map\`, the previously produced exact \`j_U=ι_{B_U}≫γ\` and the true inverse identity of γ. There is no new normalization scalar, assumed universal quotient or synthetic quadratic polynomial model.

**Acceptance boundary:** all iteration-61 Lean declarations are **source candidate U**, not compiled or kernel checked. The result is a concrete *global map candidate*; calling its codomain the intrinsic symmetric square requires categorical quotient/universal property, finite/proper/separated and diagonal collision analysis, **not** merely a Scheme colimit and q's chart identities.

### Remaining gaps after iteration 61

| ID | First unresolved original mathematical producer | Status |
|---|---|---|
| G-0 | Elaborate/kernel/axiom-check the original symmetric quotient chain 9–61, including source and target colimits, and original finite-flat D | U; no build |
| J-0/I-0 | Original Cartier-generator first-jet and original complex-point insertion cokernel filtration | Independently reported focused-checked P for exact endpoints only |
| I-1 | Identify original total insertion cokernel with geometric product-ideal length-two quotient; support H¹/Čech/S6 and graded determinant/metric identity | M |
| S1c/S1d | Original U×U common-affine atlas and local finite fixed-ring quotient q_U | U 17–20 |
| S2a/S2b | Genuine nested local invariant rings, affine overlaps, norm-principal localization, source-fixed sheaf compatibility | U 21–30 |
| S2b-C3/C4 | Original cartesian quotient norm basic opens, exact localized ring map normalization | U 31–34 |
| S2b-D1/D2 | True nested target quotient transitions, conditional local iso, global injection/open image and full open immersion | U 35–51 |
| S2b-D3 | Original two-/three-affine overlaps and exact saturated quotient image intersections | U 52–55 |
| S2c global scheme | Actual quotient diagram, locally directed scheme colimit and genuine open target charts | U 56–57 |
| S2c source diagram | True original ordered product diagram, natural q transformation, source colimit and genuine γ scheme iso | U 58–60 |
| **S2c global map** | Original \`q:B=X_C×X_C→𝒬_glued\` constructed by actual colimit map and γ inverse; exact restriction \`j_U≫q=q_U≫ι_U\` on all original affine U | **U iteration 61** |
| **S2c global equivariance** | **Prove the SAME q is invariant under the original global ordered-pair scheme swap \`τ_B\`, using actual local τ_U, j_U equivariance and joint original affine cover.** | **M — next mathematical leaf** |
| S2c surjectivity/local finiteness | Prove global q surjective on all scheme points and identify its actual local cartesian pullbacks as the q_U; obtain finiteness/properness only from justified local criteria | M |
| S2c categorical quotient | Prove global coequalizer/universal property for the actual swap action and show the glued target represents the intrinsic degree-two symmetric square | M |
| S2c separated/diagonal | Prove separatedness/properness of the target, original branch/ramified diagonal with correct collision scheme | M |
| S3/S4 | Descend genuine original finite-flat universal double D and Cartier line/ideal and degree-two universal family | M |
| M1–M4 | Smooth original global Green O(p), genus-normalized Bergman/Hodge measure and theta/metric insertion | M |
| R1–R4 | Genuine horizontal/vertical/infinite/principal arithmetic RR | M |
| V1/H1 | Haar/height/Hodge/vertical intersection/effectivity/positivity | M |
| N1/N2 | Global Mumford/Noether section and elliptic η/δ/Quillen comparisons | M |
| Z1–Z4 | Original divisor/H⁰/unit zeta and arithmetic class pole/cover geometry | M |
| D1–D3 | Faltings 2021 original moving semistable family/plumbing Green/period/δ | M |

**Next bisection:** source-level global swap invariance and surjectivity are immediate local-to-global predecessors. For swap invariance use original \`complexFibreOriginalOrderedPairSwap\`, \`complexFibreOriginalSymmetricOrderedChartSwap\`, the already sourced \`j_U\` swap square and local q_U invariance. Use the original actual j_U jointly covering scheme B to conclude the true global q is invariant. For surjectivity use the target quotient colimit chart point cover (iteration 57), actual affine q_U surjectivity (iteration 46), and exact q global chart restriction from this iteration. Do not infer coequalizer/universality from these alone.

**Acceptance:** source+separate gap note committed to the current existing Faltings branch; no Lean/Lake/CI, no kernel/axiom validation, no new branch, Parshin untouched.


## Iteration 62 — actual GLOBAL original quotient map is surjective on all scheme points (U)

**Starting HEAD:** \`0e4ce8e1e4d932534d6aad40a60db90c050f7281\`.
**Source commit:** \`dee991ab2dad13af9596b3c320f5040e178599c6\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricSurjective.lean\`.

### Backward bisection and source amendment

The previous iteration produced the genuine original global morphism \`q:B=X_C×_ℂX_C→𝒬_glued\` with the exact source-chart equation \`j_U≫q=q_U≫ι_U\` for EVERY original affine U. A categorical quotient cannot be obtained merely from this construction; first q must be shown surjective on **all scheme points**, not merely the selected complex-rational pairs or a dense subset.

Iteration 62 proves precisely this via actual local and global producers:
1. Iteration 57 supplies the genuine target scheme colimit cover: for any \`y∈𝒬_glued\`, choose an actual affine U and z∈Q_U such that its real chart open immersion sends z to y.
2. The original actual local map \`q_U:B_U→Q_U\` is surjective by iteration 46's true *integral fixed-ring inclusion and lying-over*, so choose b∈B_U with q_U(b)=z.
3. Apply the SAME original scheme-morphism identity of iteration 61 \`j_U≫q=q_U≫ι_U\` at this genuine b, obtaining \`q(j_U b)=ι_U(q_U b)=ι_U(z)=y\`.

This yields a new global theorem \`complexFibreOriginalGlobalSymmetricQuotient_surjective\`: the original q is surjective on ALL underlying scheme points, without a closed-point density shortcut, invented quotient-fibre classification, or a global categorical quotient assumption. This source is U and has **not** been elaborated/kernel checked.

### Remaining gaps after iteration 62

| ID | First unresolved producer | Status |
|---|---|---|
| G-0 | Elaborate/kernel/axiom-check new symmetric quotient sources 9–62 including both colimits, global q and surjectivity | U, unchecked |
| J-0/I-0 | Narrow original first-jet and short-exact point insertion cokernel filtration | Independently reported focused-checked P, limited to named endpoints |
| I-1 | Original product-ideal length-two collision quotient/H¹/Čech/S6/determinant and metric | M |
| S1c/S1d | Original common affine pair atlas and finite local q_U | U 17–20 |
| S2a/S2b-C4 | Actual invariant affine atlas, nested restriction, true fixed norm-principal localization and original sheaf map | U 21–34 |
| S2b-D1–D3 | Genuine nested quotient target map, local iso/open immersion, true pair/triple image overlaps | U 35–55 |
| S2c diagram/glued schemes | True original quotient/source functors, locally directed colimits, γ source iso and global q chart equality | U 56–61 |
| **S2c global surjectivity** | Genuine original \`q:B→𝒬_glued\` surjective on every underlying scheme point by real local lying-over and colimit cover | **U iteration 62** |
| **S2c global swap invariance** | **Prove \`τ_B≫q=q\` for the SAME original q via original \`j_U\` cover, scheme swap naturality and local q_U invariance.** | **M — first next leaf** |
| S2c categorical quotient | Prove actual coequalizer/universal categorical quotient of the global scheme under the real involution, with genuine quotient fibres and sheaf equalizer | M |
| S2c finite/separated/diagonal | Prove global q finite/proper and target separated; compute original collision/ramified diagonal and correct length-two branch normalization | M |
| S3/S4 | Descend actual universal finite-flat ordered double and Cartier ideal to a universal effective degree-two divisor on glued quotient | M |
| M1–M4 | Global smooth original Green O(p), genus-normalized Bergman/Hodge area and theta/metric determinant insertion | M |
| R1–R4 | True arithmetic RR horizontal/vertical/infinite/principal increments and principal decomposition | M |
| V1/H1 | Original Haar/height/Hodge/vertical intersection positivity | M |
| N1/N2 | Mumford/Noether and elliptic eta/delta/Quillen | M |
| Z1–Z4 | Original divisor/H⁰/unit class zeta pole and cover geometry | M |
| D1–D3 | Faltings 2021 semistable plumbing/Green/period/delta | M |

**Next bisection:** prove global scheme-swap invariance with the true \`complexFibreOriginalOrderedPairSwap C σ\`, local original chart swap and \`complexFibreOriginalSymmetricOrderedChartSwap_natural\`, local q_U invariance and original j_U jointly covering the ACTUAL source. Use the pinned \`Scheme.Cover.hom_ext\` from the existing original affine open cover or \`Scheme.hom_ext_of_forall\` and do not infer the global coequalizer merely from invariance. Then bisect the coequalizer into local invariant sheaf exactness, compatibility of maps into arbitrary target schemes, and local-to-global gluing.

**Acceptance:** source and ledger separately committed on existing \`codex/faltings-branch\`, no Lean/Lake/CI/kernel audit or new branch, Parshin unchanged.


## Iteration 63 — original GLOBAL quotient map is invariant under the actual scheme factor swap (U)

**Starting HEAD:** \`2dc47bc2dc2a813cad0bcd72db0202d4a4631464\`.
**New source commit:** \`d1e7cdb984209113501153c165d3788fda176018\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricSwap.lean\`.

### Backward bisection and exact original-geometry amendment

Iteration 61 constructs the SAME global original ordered-parameter morphism \`q:B=X_C×_ℂX_C→𝒬_glued\`, with exact original chart restriction \`j_U≫q=q_U≫ι_U\`. Iteration 62 proves q is surjective on all underlying scheme points. Neither suffices for a categorical **quotient of the actual swap**: the first essential predecessor is the REAL equality of scheme morphisms \`τ_B≫q=q\`, where \`τ_B\` is the original factor-exchange involution on B, not an action on a chosen abstract pair coordinate space.

The new source derives this without assuming the quotient universal property:
1. For every true affine U of the original complex curve, the original \`j_U:B_U=U×_ℂU→B\` and swaps \`τ_U,τ_B\` satisfy the genuine scheme equation \`τ_U≫j_U=j_U≫τ_B\` from \`complexFibreOriginalSymmetricOrderedChartSwap_natural\`.
2. The SAME local original affine invariant map \`q_U:B_U→Q_U\` is already proven invariant as a *scheme morphism*: \`τ_U≫q_U=q_U\` from the actual fixed-ring inclusion.
3. The exact global chart normalization \`j_U≫q=q_U≫ι_U\` transports these two equations to \`j_U≫(τ_B≫q)=j_U≫q\`. The source names this local lemma \`complexFibreOriginalGlobalSymmetricQuotient_chart_swap\`.
4. The original scheme-open \`W_U\subseteq B\` is the image of j_U and the genuine iso \`B_U≅W_U.toScheme\` has been built in iteration 19. Its inverse transports the equality from \`j_U\` to the actual open restriction \`W_U.ι\`. The \(W_U\) cover **all points of the original B** by iteration 18.
5. Pinned \`Scheme.hom_ext_of_forall\` uses these actual original open subscheme equations to conclude the global original **SCHEME-MORPHISM** identity
\[
\boxed{\quad
 \mathrm{complexFibreOriginalOrderedPairSwap}\gg
 \mathrm{complexFibreOriginalGlobalSymmetricQuotient}
   = \mathrm{complexFibreOriginalGlobalSymmetricQuotient}.
\quad}
\]

The new source uses the same original q and τ_B and includes the real nonreduced scheme structure. **It is U, uncompiled**, not a kernel-accepted theorem. It is global swap invariance, **not** yet the coequalizer/categorical quotient universal property.

### Remaining gaps after iteration 63

| ID | First remaining ORIGINAL producer | Status |
|---|---|---|
| G-0 | Lean elaboration, kernel/axiom audit for all symmetric quotient source 9–63 and global gluing | U, not run |
| J-0/I-0 | Narrow original first-jet and point-insertion cokernel filtration | Independently reported focused P for exact named endpoints only |
| I-1 | True original product-ideal collision quotient, length-two jet kernel, H¹/Čech/S6, graded determinant signs/metric | M |
| S1c/S1d | Genuine original affine pair atlas and local fixed-ring finite quotients | U 17–20 |
| S2a–C4 | Actual original invariant restrictions, fixed localization and norm-principal Zariski open cover with exact sheaf ring map | U 21–34 |
| S2b-D1–D3 | Original nested quotient open embeddings, local ring comparisons and arbitrary pair/triple image intersections | U 35–55 |
| S2c source+target | Real original quotient/source indexed functors, locally directed Scheme colimits, original γ colimit-to-B isomorphism and actual global map q with exact q_U chart normalization | U 56–61 |
| S2c q surjectivity | Global q surjective on all prime-spectrum points by actual local lying-over | U 62 |
| **S2c global swap invariance** | Actual \`τ_B≫q=q\` as scheme morphisms by genuine original affine chart swaps and open-cover scheme-map extensionality | **U iteration 63** |
| **S2c categorical quotient** | **Prove for EVERY scheme Y that morphisms \`B→Y\` invariant under the actual τ_B descend uniquely through the SAME global q, including local invariant-ring/coequalizer property and overlap compatibility.** | **M — first essential missing categorical quotient leaf** |
| S2c local finiteness/proper/separated | Identify q pullbacks to target chart opens as actual finite q_U, derive local finiteness/finite global q and target separated/proper properties | M |
| S2c diagonal | Original scheme-theoretic diagonal ramification/branch, jet/collision and universal length-two quotient comparison | M |
| S3/S4 | Descend the TRUE finite-flat original universal double and its Cartier ideal to a universal degree-two effective divisor | M |
| M1–M4 | Original global smooth positive Green O(p), normalized Bergman/Hodge area, theta/Picard/determinant metric isometry | M |
| R1–R4 | Genuine arithmetic RR horizontal, vertical, infinity and principal relation/decomposition | M |
| V1/H1 | Original Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Original Mumford/Noether and elliptic Quillen/eta/delta | M |
| Z1–Z4 | True divisor/H⁰/unit arithmetic zeta class pole and covers | M |
| D1–D3 | Faltings 2021 real semistable/plumbing moving Green/period/δ | M |

**Next bisection:** prove the local *categorical quotient* property for the REAL original affine \`q_U:B_U→Spec Γ(B_U)^{τ_U}\` on maps into an arbitrary affine target \`Spec R\`, using true \`Scheme.isoSpec\` and equivariant maps \`f∘τ_U=f\` to factor uniquely through the inclusion of fixed rings. Then lift from affine targets to an arbitrary target scheme using the original invariant-principal quotient cover and the genuine local cartesian gluing comparisons. Treat the global universal property, existence of a descended universal Cartier double and original metric/Arakelov RR as separate M until proved.

**Acceptance:** source+ledger committed separately on current Faltings branch, no Lean/Lake/CI, compiler, kernel or axiom audit. No invented global quotient property, no new branch, Parshin untouched.


### Post-iteration-63 static repository audit and exact acceptance boundary

At branch snapshot \`49191feb23d381e9cbfceaf70b87e55b6b37f8b5\`, the thirteen newly added original-symmetric/ordered-gluing Lean source files of iterations **51–63** contain **59 named theorem/definition declarations** and are all present in the same original branch. A source/tree inspection confirmed every direct \`RequestProject.*\` import resolves to a current branch file; there are no internal import cycles among these thirteen new files; no explicit line-level \`sorry\`, \`admit\`, or \`axiom\` declarations; block-comment delimiters balance and each has the expected namespace end. The cumulative ledger now has uninterrupted iteration entries **9–63**. The branch tree holds 7,566 entries.

**This is ONLY a static/lexical audit**, not a successful parser, elaborator, tactic, Lean kernel, \`#print axioms\`, Lake or CI receipt. In particular the actual \`Scheme\` functor, locally-directedness instances, colimit comparisons, global q map and global swap invariance of iterations 56–63 are all **U source candidates**, notwithstanding their mathematical intent. The separate original first-jet and insertion-filtration focused-check reports remain P only for their explicitly named checked endpoints.

**Highest-priority remaining original geometric gap:** establish categorical quotient/coequalizer **universality of the same actual q:B→𝒬_glued** for its true scheme involution τ_B. Prove the local invariant map factoring property (first for genuine target affine scheme), show morphisms compatible with actual mixed quotient overlap restrictions, and glue to arbitrary target scheme. In parallel the global target proper/separated and q finite/cartesian local structure must be checked before identifying the scheme intrinsically as Sym²; branch diagonal/collision and actual Cartier universal double descent remain separate. The full Faltings 1984 RR and 2021 degeneration results are **not** completed by this local-to-global quotient work.


## Iteration 64 — actual invariant coordinate ring has an affine equalizer factorization (U)

**Rescan starting HEAD:** \`43700db62217d231610b4c3a428dd069001838eb\`; the branch already contains distinct contributor work through iteration 63.
**New source commit:** \`0f7ea00ed3d4b12ac562986b5f1d33dc438240f6\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricAffineRingEqualizer.lean\`.

### Bisection and mathematical amendment

The original B=X_C×_ℂX_C and its colimit-glued invariant target \`𝒬_glued\` now have a candidate **global** source morphism q, its actual scheme swap invariance and surjectivity (U, iterations 61–63). A surjective invariant morphism **is not necessarily a categorical quotient**. The first missing leaf is exact factorization of invariant morphisms into each **genuine affine target**.

Iteration 64 introduces a reusable algebraic equalizer producer working for ANY source commutative ring R (not merely a ℂ-algebra) and the actual fixed subalgebra S=A^τ for a k-algebra involution τ on a commutative ring A:
1. If φ:R→A is a *ring homomorphism* satisfying τ(φ(r))=φ(r) for ALL r∈R, explicitly construct \`originalInvolutiveFixedSubalgebra_ringLift τ φ hφ:R→S\` using the ACTUAL fixed subtype, preserving one/zero/add/mul.
2. Prove the literal original inclusion \`S→A\` composed with that lift equals φ as ring maps, not only on points.
3. Prove strict uniqueness of this factorization from injectivity of the actual subtype inclusion.
4. Prove the exact necessary and sufficient condition \`(∃ψ:R→S, incl∘ψ=φ) ↔ τ∘φ=φ\`.

This is a TRUE universal ring-equalizer statement, including nilpotent elements and no division by two, and is the first essential local categorical quotient input. Importantly it does NOT yet identify the actual source affine scheme q_U or prove a global categorical quotient; both remain separate producers. This is uncompiled Lean source candidate U, not P.

### Remaining gaps after iteration 64

| ID | Exact first remaining producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/API/axiom audit for iteration 9–64 symmetric quotient chain and original double divisor | U, not run |
| J-0/I-0 | Original first-jet surjectivity and real point insertion short-exact filtration and projections | Independently reported narrowly checked P |
| I-1 | Product-ideal length-two identification, H¹/Čech/S6 derived and graded determinant/metric comparisons | M |
| S1c–S2b | True original B_U affine atlas, finite fixed-ring q_U, nested equivariant restriction/localization, triple overlaps | U 17–55 |
| S2c original diagrams/colimits | Actual source+quotient scheme diagrams, local-open colimits, global q chart normalization, q surjective and globally swap invariant | U 56–63 |
| **S2c local ring equalizer** | Factor arbitrary ring maps φ:R→A_U fixed by actual swap uniquely through \`S_U=A_U^τ\` | **U iteration 64** |
| **S2c local affine scheme factor** | **For an ACTUAL invariant scheme morphism \`f:B_U→Spec R\`, prove that its literal \`ΓSpecIso\`/f.appTop map R→Γ(B_U) is fixed; construct and uniquely characterize the original scheme factor \`Q_U=Spec S_U→Spec R\` through the SAME actual q_U** | **M — next leaf** |
| S2c global affine-target factor | Use original local affine scheme lifts, exact transitions/overlap restrictions and source/quotient diagram colimit to factor an arbitrary invariant original global B→Spec R through the SAME global q | M |
| S2c general Y factor | Extend to an arbitrary scheme target Y with genuine local target-affine descent and uniqueness | M |
| S2c finite/proper/separated | Prove local cartesian pullbacks of global q and finiteness, separated/proper glued target and original scheme diagonal ramification | M |
| S3/S4 | Descend the genuine finite-flat ordered universal double D and actual Cartier ideal to a universal effective degree-two divisor | M |
| M1–M4 | Original global smooth Green O(p), genus-normalized Bergman/Hodge area, theta/Picard/determinant metric isometry | M |
| R1–R4 | Horizontal, vertical, infinite, principal original arithmetic RR and decomposition | M |
| V1/H1 | Actual Haar/height/Hodge/intersection/positivity | M |
| N1/N2 | Mumford/Noether global same-section and elliptic η/δ/Quillen | M |
| Z1–Z4 | Original arithmetic effective divisor/H⁰-unit class zeta and cover pole | M |
| D1–D3 | 2021 actual semistable/plumbing moving Green, periods and δ | M |

**Next iteration:** attach the new universal ring lift to the actual original local \`q_U:B_U→Spec Γ(B_U)^τ\` and any genuine target affine scheme \`Spec R\`, using pinned \`Scheme.isoSpec\`, \`Scheme.ΓSpecIso_inv_naturality\`, and original \`τ_U.appTop\` to produce **scheme factorization and uniqueness**. Then separately use diagram colimit compatibility for the global affine-target universal property. Do not mark the global quotient categorical before those producers are proved.

**Acceptance:** new source and separate updated gap table directly committed to the existing Faltings branch; NO Lean/Lake/CI/compiler/kernel/axiom certification, no new branch, no Parshin edits.


## Iteration 65 — true original affine-target ΓSpec coefficients and fixedness under original scheme swap (U)

**Starting branch after iteration 64 ledger:** \`3534cca090cd11f1cda7636eb968eb0e3c27518c\`.
**New source commit:** \`ad8dd577252c5b82ee67acff086e734929ecc22c\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricAffineTargetCoefficients.lean\`.

### Backward bisection and source amendment

Iteration 64 constructed the ring-level fixed-subalgebra equalizer for ANY commutative source ring R. To deduce a *scheme-level* categorical quotient of the same original affine product chart, we must attach arbitrary geometric maps \`f:B_U=U×_ℂU→Spec R\` to the ORIGINAL affine Γ(B_U) coordinate ring, **without** treating the Γ–Spec equivalence as a definitional equality and without requiring a ℂ-algebra on R.

The new source:
1. Proves a generic affine-scheme Γ–Spec reconstruction
\[
  B.isoSpec.hom \gg
    \operatorname{Spec}\bigl((\GammaSpecIso_R)^{-1}\gg f.appTop\bigr)
    = f
\]
for ANY affine scheme B and any target \`Spec R\`, using actual \`Scheme.toSpecΓ_naturality\`, pinned \`Spec.map_comp\` and the \`toSpecΓ_SpecMap_ΓSpecIso_inv\` triangle identity.
2. Constructs the genuine original coefficient ring map \`complexFibreOriginalSymmetricAffineTargetRingMap C σ U f:R→Γ(B_U,⊤)\` from \`(ΓSpecIso R).inv≫f.appTop\`, with no synthetic affine model and no arbitrary choice of scalar field on R.
3. Proves that if \`τ_U≫f=f\` is an equality of ORIGINAL scheme morphisms for the true original factor-swap \`τ_U:B_U→B_U\`, then **every** original coefficient is fixed:
\[
    \tau_U^*(\phi_f(r))=\phi_f(r)\quad(\forall r\in R),
\]
applying the actual original \`appTop\` contravariance to the SAME scheme morphism f and identifying it with the previously constructed original \`Γ(B_U)\` ℂ-algebra involution. No reduced-point evaluation or closed-point restriction is used.
4. Packages this all-coefficients criterion for the next unique factorization through \`S_U=Γ(B_U)^{τ_U}\`.

The **local actual q_U scheme factorization and uniqueness** are still NOT constructed. Nor is the global q or arbitrary target descent a categorical quotient. This is U uncompiled source only.

### Remaining gaps after iteration 65

| ID | Exact remaining original producer | Status |
|---|---|---|
| G-0 | Lean/parser/elaboration/kernel/axiom certification for symmetric quotient iterations 9–65, especially ΓSpec naturality/colimit maps | U; no build |
| J-0/I-0 | Original narrow first-jet and original complex-point short-exact cokernel insertion filtration | Independently reported checked P |
| I-1 | Original product-ideal double-point quotient/collision; H¹/Čech/S6, determinant signs/metric | M |
| S1c–S2b | Original ordered pair affine scheme cover, fixed-ring q_U, invariant localization/overlap diagrams | U 17–55 |
| S2c global q | Original source and quotient scheme colimits, actual global q, surjectivity and scheme-swap invariance | U 56–63 |
| S2c affine ring equalizer | Unique ring factorization of invariant R→A_U through actual A_U^τ | U 64 |
| **S2c affine scheme coefficients** | Actual ΓSpec reconstruction of f:B_U→Spec R from φ_f:R→A_U and τ_U-invariance of coefficients | **U iteration 65** |
| **S2c local affine q_U universal** | **Construct an ACTUAL scheme map \`bar f:Q_U=Spec S_U→Spec R\`, prove \`q_U≫bar f=f\` and uniqueness among all such maps, directly from original φ_f factorization and the ΓSpec/Spec fully faithful equivalence.** | **M — next first leaf** |
| S2c global affine q universal | Glue these local affine factorizations through genuine quotient transition cocycles/diagram colimit and original q normalization for f:B→Spec R | M |
| S2c general Y | General categorical quotient universality for actual B→Y invariant under τ_B, for arbitrary target schemes Y | M |
| S2c structural/ramification | Local q cartesian/finite criteria, global q finite, target separated/proper, original diagonal branch/collision scheme | M |
| S3/S4 | Descend true original finite-flat universal double and Cartier ideal to universal effective degree-two divisor | M |
| M1–M4 | Original global smooth Green O(p), normalized canonical Bergman/Hodge measure, theta/insertion metric | M |
| R1–R4 | Original horizontal/vertical/infinity/principal arithmetic RR plus divisor decomposition | M |
| V1/H1 | Haar/height/Hodge/vertical intersection/positivity | M |
| N1/N2 | Global Mumford/Noether and elliptic η/δ/Quillen | M |
| Z1–Z4 | Original effective divisor/H⁰-unit class zeta pole and covers | M |
| D1–D3 | Faltings 2021 moving semistable/plumbing Green/period/δ | M |

**Next iteration:** the ring map \`φ_f:R→A_U\` has been shown fixed. Apply iteration-64's actual ring lift \`R→S_U\`, define the ORIGINAL quotient target scheme map as \`Spec.map\`, and prove the factorization \`q_U≫bar f=f\` by the *same* original affine ΓSpec reconstruction. Prove uniqueness using the faithfulness \`Spec.homEquiv\` and injectivity of the literal subalgebra inclusion; do not assume q_U is an epi merely from topological surjectivity.

**Acceptance:** new source and separate gap note on current existing Faltings branch, no Lean/Lake/CI/kernel or axiom proof receipt, no new branch or Parshin edits.


## Iteration 66 — actual original local q_U factors invariant morphisms to arbitrary affine targets (U)

**Starting head:** \`2c9b0c6f690a5d1c85d2b103a7ed9e4f174ab49c\`.
**New source commit:** \`110c397d2c5e4ce876fc0648e10ba77c05ac0048\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricLocalAffineFactor.lean\`.

### Bisection and source amendment

After iteration 65's ACTUAL Γ–Spec reconstruction of arbitrary \`f:B_U→Spec R\`, the exact \`R→A_U\` coefficient map is fixed by the original scheme involution when \`τ_U≫f=f\`. Iteration 64 then supplies the *literal* fixed-subalgebra ring lift \`ψ:R→S_U=A_U^{τ_U}\`. The remaining first local geometric producer is the **same real original** finite quotient chart \`q_U:B_U→Spec S_U\`, not an unrelated symmetric polynomial model.

Iteration 66:
1. Defines \`complexFibreOriginalSymmetricLocalAffineTargetFactor\`, a real scheme morphism \`\bar f:Q_U=Spec S_U→Spec R\` induced by \`Spec.map\` of the exact ring lift \`ψ\`. Its target R is an **arbitrary commutative ring**, not required to be a ℂ-algebra.
2. Uses the existing actual original \`q_U=B_U.isoSpec.hom≫Spec.map(S_U↪A_U)\` and the strict \`R→S_U→A_U = φ_f:R→A_U\` ring equality from iteration 64.
3. Via the pinned contravariance of \`Spec.map\` and the iteration-65 Γ–Spec reconstruction, proves the **whole original SCHEME-MORPHISM** factorization
\[
\boxed{q_U\gg\bar f=f:B_U\to\operatorname{Spec}R.}
\]
The actual affine source, true original sheaf map, nilpotent ring carriers and genuine τ_U action are retained. No categorical quotient was *assumed* for the construction.

**Important:** at iteration 66 the factor's **existence** is source-produced but strict **uniqueness among arbitrary scheme maps Q_U→Spec R** still needs a separate proof. No global categorical quotient of B→𝒬_glued or arbitrary Y is asserted. All new Lean remains U, uncompiled.

### Remaining gaps after iteration 66

| ID | First missing producer | Status |
|---|---|---|
| G-0 | Lean elaboration/kernel/axiom/CI certification of symmetric quotient sources 9–66 and true finite-flat double | U, unchecked |
| J-0/I-0 | First-jet surjectivity and original point insertion short exactness plus projections | Reported narrow checked P from independent receipts |
| I-1 | Original product-ideal length-two double and collision, H¹/S6/Čech determinant/metric insertion | M |
| S1c–S2b | Original B_U source affine pair cover, local finite q_U, invariant norm localization and mixed overlap/triple | U 17–55 |
| S2c diagrams/global q | Actual B/Q functors and colimits, real global q with local chart normalization, surjectivity/swap invariance | U 56–63 |
| S2c affine equalizer/ΓSpec | Factor arbitrary ring map through A_U^τ; reconstruct actual affine-target f from original Γ and prove its coefficients fixed | U 64–65 |
| **S2c local affine factor existence** | Construct true original \`Q_U→Spec R\` satisfying \`q_U≫\bar f=f\` for arbitrary invariant \`B_U→Spec R\` | **U iteration 66** |
| **S2c local affine uniqueness** | **Given ANY two scheme morphisms \`g,h:Q_U→Spec R\` with \`q_U≫g=q_U≫h\`, prove \`g=h\` from the literal original fixed-subring inclusion, affine ΓSpec equivalence and faithful Spec.** | **M — next first leaf** |
| S2c global affine factor | Glue original local affine target factors along t_UV and all actual scheme open overlaps to a morphism \`𝒬_glued→Spec R\`, proving equality with f after the original global q | M |
| S2c arbitrary target | Construct and uniquely glue factors of swap-invariant \`B→Y\` for any target scheme Y, without assuming Y affine or separated | M |
| S2c finite/separated/diagonal | Prove q local cartesian/finite, global q finite/proper, quotient target separated and correct original branch/collision | M |
| S3/S4 | Descend real original finite-flat universal degree-two D and Cartier ideal, recover universal effective divisor | M |
| M1–M4 | Global original smooth Green O(p), normalized Bergman/Hodge area, theta/insertion metric comparison | M |
| R1–R4 | Genuine original horizontal/vertical/infinity/principal arithmetic RR and divisors | M |
| V1/H1 | Haar/height/Hodge/intersection/positivity | M |
| N1/N2 | Mumford/Noether/elliptic η,δ,Quillen | M |
| Z1–Z4 | Original divisor/H⁰-unit zeta lattice and class-pole geometry | M |
| D1–D3 | Faltings 2021 semistable/plumbing moving Green/period/δ | M |

**Next bisection:** derive local uniqueness by reducing arbitrary \`g:Spec S_U→Spec R\` to \`Spec.map ψ\` via pinned \`Spec.map_surjective\`. From \`q_U≫g=f\` and the true \`B_U.isoSpec\`, use \`Spec.map_inj\` to compare coefficient maps after the literal injection \`S_U→A_U\`. Then invoke iteration-64 strict uniqueness of ring lift. Separately, use original cocone/universal diagram to make the local factorizations a compatible family on original nested U⊆V, before gluing globally.

**Acceptance:** source and updated gap ledger committed on existing original Faltings branch. No Lean/Lake/CI/kernel/axiom proof receipt or new branch; Parshin untouched.


## Iteration 67 — actual original local q_U satisfies unique affine-target quotient factorization (U)

**Starting iteration-66 ledger head:** \`5e98b4d2fdaddc307082229174851b53432b2a4d\`.
**New source commit:** \`b5745a9af0d186318b7b98f0ec0271ddf88e84be\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricLocalAffineUniversal.lean\`.

### Backward bisection and exact original amendment

The iteration-66 genuine original affine scheme factor map \`Q_U=Spec S_U→Spec R\` exists for every \`f:B_U→Spec R\` invariant under the ACTUAL original scheme swap, but without uniqueness one cannot claim any categorical quotient property. Moreover **scheme-point surjectivity alone is not a legitimate substitute for scheme morphism cancellation**.

Iteration 67 proves the missing affine-target uniqueness by actual invariant ring geometry:
1. For **arbitrary** morphisms \`g,h:Q_U=Spec S_U→Spec R\` with \`q_U≫g=q_U≫h\`, use pinned \`Spec.preimage\` and \`Spec.map_preimage\` to write \`g=Spec.map ψ_g\` and \`h=Spec.map ψ_h\`, where \`ψ_g,ψ_h:R→S_U\`.
2. The *same* original \`q_U=B_U.isoSpec.hom≫Spec.map(inc)\` has the literal invariant ring inclusion \`inc:S_U↪A_U=Γ(B_U,⊤)\`. Cancel the actual **scheme isomorphism** \`B_U.isoSpec\` and apply pinned \`Spec.map_inj\`, obtaining the exact coefficient equality \`ψ_g≫inc=ψ_h≫inc\`.
3. Injectivity of the true invariant subalgebra subtype inclusion implies \`ψ_g=ψ_h\`; by faithfulness of Spec, \`g=h\` AS WHOLE SCHEME MORPHISMS. No reducedness or rational-point condition is used.
4. Combine this \`complexFibreOriginalSymmetricLocalAffineTarget_cancel\` with iteration 66's actual original factorization to prove \`complexFibreOriginalSymmetricLocalAffineTarget_existsUnique\`:
\[
   \forall R\ {\rm commutative},\;
   \forall f:B_U\to\operatorname{Spec}R,\;
   \tau_U\gg f=f
   \quad\Longrightarrow\quad
   \exists!\bar f:Q_U\to\operatorname{Spec}R,\quad
   q_U\gg\bar f=f.
\]
This is the **real local affine-target categorical quotient property** as an uncompiled Lean candidate U, not the global quotient and not the arbitrary nonaffine target theorem.

### Remaining gaps after iteration 67

| ID | Exact first missing mathematical producer | Status |
|---|---|---|
| G-0 | Parser/elaboration/kernel/axiom certification for original symmetric quotient sources 9–67, especially local ΓSpec and colimit | U, no build |
| J-0/I-0 | Original first-jet and complex-point cokernel filtration | Narrow P as independently reported; downstream remains M |
| I-1 | Original product-ideal length-two quotient and collision, H¹/Čech/S6, determinant and metrics | M |
| S1c–S2b | True original affine source/quotient atlas, invariant principal localizations and overlap/triple scheme structure | U 17–55 |
| S2c source/target | Original source/quotient diagram colimits, global q, actual q chart equations, q surjective and swap invariant | U 56–63 |
| S2c local ring/coefficients | Genuine fixed-ring equalizer and actual affine target ΓSpec ring map invariant under scheme swap | U 64–65 |
| S2c affine factor existence | True original q_U factorization \`q_U≫bar f=f\` for invariant \`f:B_U→Spec R\` | U 66 |
| **S2c local affine factor uniqueness** | Cancellation of q_U against arbitrary affine target morphisms, combined with existence to give unique factorization | **U iteration 67** |
| **S2c global affine target** | **For \`f:B→Spec R\` invariant under the TRUE original global τ_B, construct compatible local \`f_U:Q_U→Spec R\` by the iteration-67 unique local factors and show they form an actual cocone on the ORIGINAL quotient diagram. Use its *genuine* colimit to construct \`bar f:𝒬_glued→Spec R\` with \`q≫bar f=f\`; prove uniqueness on target affine charts.** | **M — next first leaf** |
| S2c arbitrary Y | Extend categorical factorization and uniqueness to every target scheme Y; manage nonaffine target open preimages and descent | M |
| S2c finite/separated/diagonal | Establish actual cartesian local q pullbacks, finite/global proper, target separated and correct original diagonal ramification/length-two collision | M |
| S3/S4 | Descend true original universal finite-flat degree-two divisor D and Cartier line/ideal | M |
| M1–M4 | Global original smooth Green O(p), normalized Bergman/Hodge area, theta/determinant insertion | M |
| R1–R4 | Genuine original arithmetic RR horizontal, vertical, infinity and principal relations/decomposition | M |
| V1/H1 | Haar/height/Hodge/intersection positivity | M |
| N1/N2 | Mumford/Noether and elliptic η/δ/Quillen | M |
| Z1–Z4 | Original divisor/H⁰-unit class zeta and cover pole | M |
| D1–D3 | Faltings 2021 moving semistable/plumbing Green/period/δ | M |

**Next bisection:** for any true global affine-target \`f:B→Spec R\` satisfying \`τ_B≫f=f\`, restrict it to each original \`j_U:B_U→B\`, show this is fixed by \`τ_U\` via the checked original j_U swap square, and obtain the **unique** \`Q_U→Spec R\` factor from iteration 67. Use the actual original nested \`r_UV, t_UV\` q/r/t square and the affine-target cancellation of q_U to prove local factors are natural. Then invoke pinned colimit.desc. Do not assume the local universal factors agree without proof, and do not generalize to arbitrary Y before this cocone is built.

**Acceptance:** source and updated gap ledger pushed to existing Faltings branch; no Lean/Lake/CI/parser/kernel/axiom receipt, no new branch, Parshin unchanged.


## Iteration 68 — invariant original GLOBAL affine-target morphism yields an ACTUAL quotient-chart cocone (U)

**Starting head:** \`4fdcf4921ef22aca3820b675a02dc6f50b3bf4ef\`.
**New source commit:** \`d117d6af1d3b6fabab54bc6e8e7536545653b5ac\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricGlobalAffineCocone.lean\`.

### Bisection and actual mathematical amendment

The current global symmetric candidate \`q:B=X_C×_ℂX_C→𝒬_glued\` was produced from the colimit of the ACTUAL original q_U charts (iterations 56–63). Iteration 67 proves the narrow local affine-target universal property of each \`q_U:B_U→Q_U\`. A global affine-target quotient theorem **does not follow until the local factors satisfy the exact true transition cocycle**; this is the next missing leaf.

For an arbitrary commutative ring R and a genuine **global** scheme morphism \`f:B→Spec R\` satisfying \`τ_B≫f=f\` for the same actual original global swap:
1. Restrict along every actual original open immersion \`j_U:B_U→B\`, \`f_U=j_U≫f\`. The original genuine scheme-swap naturality \`τ_U≫j_U=j_U≫τ_B\` proves the full scheme equation \`τ_U≫f_U=f_U\`.
2. Use iteration-67 actual local quotient universality to construct \`\bar f_U:Q_U→Spec R\` and its literal factorization \`q_U≫\bar f_U=j_U≫f\`.
3. For every original inclusion U⊆V, prove \`t_{UV}≫\bar f_V=\bar f_U\` AS A GENUINE SCHEME-MORPHISM equation, not merely on complex points: precompose both sides with the SAME q_U, use the actual q/r/t commuting square from iteration 35, original source nested \`r_{UV}≫j_V=j_U\`, and invoke the **iteration-67 affine-target cancellation** of q_U.
4. Package these actual local factors as \`complexFibreOriginalSymmetricGlobalAffineTargetCocone\` on the SAME quotient scheme diagram \`Q: (X_C.affineOpens)⥤Scheme\`, suitable for its genuine colimit.

The source constructs a **real cocone candidate** (U, not compiled). The next separate missing leaf is applying \`colimit.desc\` and proving it produces an actual GLOBAL morphism \`\bar f:𝒬_glued→Spec R\` satisfying \`q≫\bar f=f\`, followed by uniqueness using the true jointly-surjective quotient chart open cover and scheme-map locality. None of that is claimed already by the cocone source.

### Remaining gaps after iteration 68

| ID | First remaining actual producer | Status |
|---|---|---|
| G-0 | Lean/kernel/axiom certification for symmetric quotient sources 9–68 including local ΓSpec/colimit | U, unchecked |
| J-0/I-0 | Real first-jet and narrow original insertion cokernel filtration | Independently reported focused checked P only for named endpoints |
| I-1 | Actual double product-ideal quotient, collision length-two/H¹/Čech/determinant/metric | M |
| S1c–S2b | Real original pair open atlas, finite local q_U, true invariant principal and overlap gluing | U 17–55 |
| S2c original diagrams/global | Two original scheme colimits, real global q and q surjective/swap invariant | U 56–63 |
| S2c local affine universal | Ring fixed equalizer, genuine ΓSpec affine map, exact local factor and uniqueness | U 64–67 |
| **S2c global affine chart cocone** | Strictly natural \`Q_U→Spec R\` factor family of the SAME global original swap-invariant f:B→Spec R | **U iteration 68** |
| **S2c global affine factor existence** | **Form \`bar f := colimit.desc(Q, originalAffineTargetCocone)\` on the SAME current glued quotient scheme and prove \`q≫bar f=f\` via original source affine j_U cover, exact global q chart equation, and cocone colimit.** | **M — first next leaf** |
| S2c global affine uniqueness | Prove a factor Q_glued→Spec R is unique by restriction to each actual open quotient chart and local q_U cancellation | M |
| S2c arbitrary nonaffine Y | Prove categorical quotient factorization/uniqueness for invariant B→Y into any scheme Y with genuine target open descent | M |
| S2c finite/proper/diagonal | True global q local cartesian/finite properties, target proper/separated and ramified diagonal/collision | M |
| S3/S4 | Descend genuine original finite-flat double D, Cartier ideal and universal degree-two divisor | M |
| M1–M4 | Global positive smooth original Green O(p), canonical Bergman/Hodge area, theta/insertion metric isometry | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR plus global decomposition | M |
| V1/H1 | Original Haar/height/Hodge/vertical intersection positivity | M |
| N1/N2 | Global Mumford/Noether and elliptic η/δ/Quillen | M |
| Z1–Z4 | Original effective divisor/H⁰-unit class zeta and cover pole | M |
| D1–D3 | Faltings 2021 moving semistable/plumbing Green/period/δ | M |

**Next iteration:** use the pinned colimit universal property of the **same** \`complexFibreOriginalSymmetricQuotientDiagram\` and the strict cocone just constructed to define \`bar f\`. Prove \`j_U≫(q≫bar f)=j_U≫f\` on every original affine source chart, then use genuine \`W_U\` open-cover scheme map extensionality; separately prove uniqueness by colimit chart extensionality. Do NOT assert arbitrary-target categorical quotient without these checks.

**Acceptance:** source and gap ledger separately committed to the existing Faltings branch; no Lean/Lake/CI, kernel/axiom certification, no new branch, Parshin untouched.


## Iteration 69 — SAME original global q uniquely factors every invariant morphism into an AFFINE target (U)

**Starting head:** \`a8884c14b7b06416555820d3a87a0272e00af1d4\`.
**New source commit:** \`49a0ccbfce48a222b9241ed35a0f0635418ee7dc\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalSymmetricGlobalAffineUniversal.lean\`.

### Backward bisection and substantive geometric amendment

The iteration-68 actual quotient-chart cocone contains **strictly natural local affine-target factors** for any f:B→Spec R invariant under the SAME original global scheme swap τ_B, where B=X_C×_ℂX_C. It is not sufficient simply to state that a colimit exists; both the global arrow and its equality with f after the original q must be proved.

The new source makes the original *global affine-target* quotient factorization precise:

1. **Construct the actual global factor:** \`complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ f hf := colimit.desc(QDiagram, originalAffineTargetCocone)\`, a morphism \`\bar f:𝒬_glued→Spec R\`. The domain is exactly the existing colimit-glued original invariant quotient scheme of iteration 57, not a replacement abstract quotient.
2. **Normalize on the actual quotient charts:** pinned \`colimit.ι_desc\` proves the whole scheme equation \`ι_U≫bar f=bar f_U\`, where each \`bar f_U\` is the same actual local factor from iterations 66–68.
3. **Prove the SAME global q factorization:** use original \`j_U≫q=q_U≫ι_U\` (iteration 61), the actual \`q_U≫bar f_U=j_U≫f\` (iteration 68), and the true original Zariski open cover \`W_U=image(j_U)\` (iterations 18–19). Each original \`j_U\` has the same actual scheme iso \`B_U≅W_U.toScheme\`; pinned \`Scheme.hom_ext_of_forall\` therefore yields
\[
     q\gg\bar f=f:B\to\operatorname{Spec}R
\]
as an equality of entire SCHEME morphisms, not merely closed-point equality.
4. **Prove uniqueness:** if g,h:𝒬_glued→Spec R satisfy q≫g=q≫h, restrict through EVERY actual quotient colimit chart ι_U, use \`j_U≫q=q_U≫ι_U\` and iteration-67 **local affine-target cancellation** of q_U, then invoke pinned \`colimit.hom_ext\` to obtain \`g=h\`.
5. Package existence and uniqueness into the genuine **GLOBAL AFFINE-TARGET** statement: for ANY commutative ring R and swap-invariant original f:B→Spec R there exists a unique \`\bar f:𝒬_glued→Spec R\` with q≫bar f=f.

This is a new substantial source-level original categorical quotient result **FOR AFFINE TARGET SCHEMES ONLY** (U, uncompiled). It does NOT prove universal factorization into an arbitrary possibly nonaffine Y, target properness/separatedness, diagonal branch/collision, or descent of original universal Cartier double. These are separate next producers; do not relabel the full intrinsic Sym² or Faltings 1984/2021 as proved.

### Remaining gaps after iteration 69

| ID | First missing original producer | Status |
|---|---|---|
| G-0 | Lean/parser/elaboration/kernel/axiom certification for iterations 9–69 and original universal D | U, no source-bound check |
| J-0/I-0 | Original Cartier first-jet surjectivity and true point insertion short exactness/projections | Narrow independently reported checked P |
| I-1 | True original product-ideal collision quotient/length-two jet, H¹/Čech/S6 determinant signs and metric insertion | M |
| S1c–S2b | Actual original affine ordered product atlas, finite local fixed-ring q_U, invariant-principal overlaps, mixed/triple gluings | U 17–55 |
| S2c actual global candidate | Original source and quotient scheme diagram colimits, global q chart normalization, scheme swap invariance and surjectivity | U 56–63 |
| S2c local categorical | Ring fixed equalizer, real ΓSpec affine coefficients, local q_U affine factor existence/uniqueness | U 64–67 |
| S2c global cocone | Actual original global f:B→Spec R invariant under τ_B gives a strict natural family of Q_U→Spec R factors | U 68 |
| **S2c global AFFINE categorical** | Exact unique factorization of invariant original \`f:B→Spec R\` through SAME global q using original source cover and quotient colimit charts | **U iteration 69** |
| **S2c arbitrary-target categorical** | **For arbitrary scheme Y (not necessarily affine/separated), prove a swap-invariant morphism f:B→Y uniquely descends through q. First show inverse images of affine target opens yield saturated original opens and descend to opens in Q_glued using the finite group quotient; construct local affine-target factors and glue compatibly.** | **M — first next major mathematical gap** |
| S2c local q/cartesian/finite | Show genuine q pullback along Q_U chart is q_U, hence global q finite; prove target separated/proper | M |
| S2c diagonal | Compute true branch divisor along original diagonal, collision jets and normalized length-two universal family | M |
| S3/S4 | Descend actual original finite-flat universal double D and its Cartier ideal, universal effective degree-two divisor | M |
| M1–M4 | Global smooth positive original Green O(p), genus-normalized Bergman/Hodge measure and theta/insertion isometry | M |
| R1–R4 | Actual original arithmetic RR horizontal/vertical/infinity/principal increments and decomposition | M |
| V1/H1 | Actual Haar/height/Hodge/vertical intersection positivity | M |
| N1/N2 | Original global Mumford/Noether and elliptic eta/delta/Quillen | M |
| Z1–Z4 | Original effective divisor/H⁰-unit class zeta pole and covers | M |
| D1–D3 | Faltings 2021 true moving semistable/plumbing Green/period/δ | M |

**Next bisection:** to obtain the full categorical quotient in SCHEMES for arbitrary target Y, avoid the invalid shortcut "every invariant f locally lands in one target affine open." A stable finite-orbit source affine chart need not map into a single affine target without justified affineness/separatedness. Instead use the **true finite integral local maps q_U**, genuine original invariant-principal affine covers and the preimage descent of target affine opens to produce open subquotients. Show f maps each saturated original open into its specified target affine open, get unique local factors, prove their overlap agreements, and glue. Also separately audit global finiteness/cartesian local structure, essential for the saturation mechanism.

**Acceptance:** code and gap ledger committed on existing \`codex/faltings-branch\`, no Lean/Lake/CI/compiler/kernel/axiom check, no new branch, Parshin untouched.


## Iteration 70 — global q's true preimage of an actual quotient colimit chart is the original source pair open (U)

**Starting head:** \`0f6f7c42e3c57fd119abbb5baf261f0bf74fd62f\`.
**New source commit:** \`80385725a7d9d3c632bf7090c30663b876715cf9\`.
**Module:** \`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricChartPreimage.lean\`.

### Bisection and source amendment

Iteration 69 adds a source-level unique global AFFINE-target factorization through the actual q:B→𝒬_glued. To extend to arbitrary target schemes and to establish finiteness of q, the essential independent geometric gate is the **cartesian chart locality of the SAME original q**. Merely knowing the quotient target 𝒬_glued is an open chart colimit and the map q restricts to q_U on j_U does not prove q⁻¹(ι_U(Q_U))=j_U(B_U): extra components of the source could lie over the target chart.

Iteration 70 constructs the exact ORIGINAL ZARISKI open equality
\[
  q^{-1}\bigl(\iota_U(Q_U)\bigr)
    = W_U = \operatorname{pr}_1^{-1}(U)\cap\operatorname{pr}_2^{-1}(U)
    \quad\subset B=X_C\times_\mathbf C X_C.
\]
The source proof handles **all scheme points, not only rational/closed pairs**:
1. Pick an actual B_V chart containing any point b∈B by iteration 18's original pair-open cover. The global q chart equation gives q(b)=ι_V(q_V(b_V)).
2. If q(b) lies in ι_U(Q_U), the pinned **\`Scheme.IsLocallyDirected.ι_eq_ι_iff\`** for the SAME true quotient colimit diagram (iteration 57) supplies an ACTUAL lower quotient chart T with an actual z∈Q_T mapping to the same q_V(b_V) and the chosen Q_U point. This is not an invented quotient-fibre orbit classification.
3. Apply the previous original saturated nested image formula **\`q_V^{-1}(range(t_TV))=range(r_TV)\`** from iteration 54 to the SAME local q_V. It yields a true b_T∈B_T mapping to b_V.
4. Transport through strict original source inclusions \`r_TV≫j_V=j_T\`, \`r_TU≫j_U=j_T\`, giving b∈range(j_U)=W_U.
5. Conversely, b∈W_U lifts through the genuine original chart j_U and the same global q chart equation ensures q(b)∈ι_U(Q_U).
6. Conclude equality of Zariski opens on the actual original B; nilpotent-scheme structure is not being inferred from an assertion that all points are closed.

The next **separate** missing producer is the scheme-level **CARTESIAN original local quotient square** from this exact open equality plus the previous original \`B_U≅W_U.toScheme\`, \`j_U≫q=q_U≫ι_U\`:
\[
\begin{CD}
B_U @>{q_U}>> Q_U\\
@V{j_U}VV @VV{\iota_U}V\\
B @>{q}>> \mathcal Q_{\rm glued}.
\end{CD}
\]
Use pinned \`IsOpenImmersion.isPullback\` and image/open equalities, not simply a topological equality. Finiteness of global q can then be obtained from actual local q_U once target-open locality/finite morphism stability is verified. Both remain M until produced.

**Validation:** source U, no Lean/Lake/CI/parser/elaboration/kernel/axiom check; a generic colimit and nested saturation API is reused from previously uncompiled U sources.

### Remaining gaps after iteration 70

| ID | Exact first remaining original producer | State |
|---|---|---|
| G-0 | Lean/kernel/axiom verification for original symmetric quotient source 9–70 and true universal double | U, unchecked |
| J-0/I-0 | Original narrow first-jet and point insertion cokernel short-exact producer | Separately reported checked P for exact named endpoints |
| I-1 | Actual product-ideal/collision length-two quotient, H¹/Čech/S6/determinant/metric | M |
| S1c–S2b | Original affine product atlas, local finite q_U, invariant norm-principal and mixed/triple overlap | U 17–55 |
| S2c source/target | Original source and quotient colimit, actual global q with original chart equation, swap invariance and surjectivity | U 56–63 |
| S2c global affine universal | Original ring equalizer, local affine quotient, global cocone and unique factorization into any affine Spec R | U 64–69 |
| **S2c global chart OPEN saturation** | q preimage of each genuine quotient colimit chart equals the corresponding original ordered pair Zariski source W_U | **U iteration 70** |
| **S2c original chart CARTESIAN** | **Show the same original chart commutative q_U/j_U/ι_U/q square is a SCHEME pullback, using the exact preimage equality and pinned open-immersion base-change.** | **M — next leaf** |
| S2c global q finite/proper | Derive true finite morphism q from its cartesian local q_U pullbacks and target open cover; independently prove quotient target separated/proper | M |
| S2c arbitrary-target quotient | Use actual chart saturation, local geometric affine target descents and overlap gluing to prove universality for arbitrary target scheme Y | M |
| S2c diagonal/branch | Original ramified diagonal, collision jets and correct length-two quotient sheaf | M |
| S3/S4 | Effective Cartier descent of original finite-flat universal double and universal degree-two divisor | M |
| M1–M4 | Original global smooth Green O(p), canonical Bergman/Hodge measure, theta/determinant metric | M |
| R1–R4 | Genuine original arithmetic RR horizontal/vertical/infinite/principal and decomposition | M |
| V1/H1 | Haar/height/Hodge/component intersection/positivity | M |
| N1/N2 | Mumford/Noether/elliptic η/δ/Quillen | M |
| Z1–Z4 | Original effective divisor/H⁰-unit zeta/class pole and covers | M |
| D1–D3 | Faltings 2021 semistable/plumbing moving Green, periods and δ | M |

**Next iteration:** use the EXACT original source scheme j_U with already proved \`range(j_U)=W_U\`, the target open immersion ι_U and iteration-70 equality \`q^{-1}(ι_U.opensRange)=W_U\`. The original commuting j/q square and \`IsOpenImmersion.isPullback\` should construct the actual CARTESIAN square, then apply the local criteria for finiteness, finite presentation as appropriate. Keep global categorical quotient and universal double descent open.

**Acceptance:** source and updated gap table committed on the original existing \`codex/faltings-branch\`, no new branch, Parshin unchanged, no Lean compilation.


## Iteration 71 — TRUE original global q is cartesian over EVERY glued quotient affine chart (U)

**Starting head:** \`4127ffd58f5f1fbe6fd8b06be91c119952cc267f\`.
**Source commit:** \`3c3648b4e104df261f1c487ddbedbb64e240591e\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricChartCartesian.lean\`.

### Backward bisection and concrete original-scheme amendment

Iteration 70 provides the original saturated open-image equality \`q⁻¹(ι_U(Q_U))=W_U\` on the actual ordered-pair scheme B. It must now be promoted to genuine **cartesianness** of the SAME q with the SAME original chart q_U, because later finite morphism descent, sheaf restrictions and universal Cartier D comparisons cannot be deduced solely from the underlying set-theoretic image.

This iteration:
1. Uses the previously checked-at-source equality \`range(j_U)=W_U\` and actual \`IsOpenImmersion j_U\` to identify the original source **SCHEME OPEN** \`j_U.opensRange=W_U\`, not just equality on complex-valued rational pairs.
2. Combines this with iteration 70's exact \`q⁻¹(i_U.opensRange)=W_U\`, proving \`q⁻¹(i_U.opensRange)=j_U.opensRange\` AS AN OPEN equality of the SAME original B.
3. The existing iteration-61 chart factorization \`j_U≫q=q_U≫i_U\` is an equality of actual **scheme morphisms**, not a pointwise relation.
4. Invokes pinned \`IsOpenImmersion.isPullback\` with these TWO original open immersions j_U and i_U and the exact scheme commuting/open-range equations to produce
\[
\boxed{\begin{CD}
 B_U @>{q_U}>> Q_U\\
 @V{j_U}VV @VV{i_U}V\\
 B @>{q}>> {\mathcal Q}_{\rm glued}
\end{CD}\quad\text{is CARTESIAN in schemes.}}
\]
In particular the local base change includes the true original nilpotent structure and structure sheaf, rather than a bijection of topological points.

This is a **source-level U candidate**. It has NOT passed Lean compilation/kernel/axiom certification. The global q finite/local structural theorem and arbitrary-target categorical quotient remain separate unsolved mathematical producers, as do original universal double divisor descent, diagonal branch/collision and Faltings metrics/RR.

### Remaining gaps after iteration 71

| ID | Exact first missing original producer | Status |
|---|---|---|
| G-0 | Lean parser/elaboration/kernel/axiom check of all symmetric quotient 9–71, including locally directed colimits/cartesian q | U, unchecked |
| J-0/I-0 | True first-jet and narrow original point cokernel filtration with two projection squares | Independently reported checked P only for named endpoints |
| I-1 | Original product-ideal collision quotient/length-two H¹/Čech/S6/determinant/metric comparison | M |
| S1c–S2b | Genuine original affine pair source cover, fixed quotient q_U and invariant norm overlap/gluing | U 17–55 |
| S2c original glued global | Original source/target colimit schemes, global q, true q surjectivity, swap invariance | U 56–63 |
| S2c global affine quotient | Actual fixed-ring equalizer, real local ΓSpec factorization/uniqueness, cocone and global affine-target quotient universal property | U 64–69 |
| S2c chart open saturation | Actual global q preimage of quotient chart i_U range is original W_U source open | U 70 |
| **S2c chart cartesian** | EXACT original scheme q_U/j_U/i_U/q square is cartesian via pinned open immersion base-change property | **U iteration 71** |
| **S2c q GLOBAL finite** | **Use the true cartesian squares and original local q_U IsFinite to prove the SAME global q is a finite morphism using the true quotient affine open chart cover and IsZariskiLocalAtTarget.** | **M — next mathematical leaf** |
| S2c arbitrary-target categorical | Prove global quotient universality for arbitrary nonaffine scheme Y, using descent of saturated target-affine open preimages | M |
| S2c target proper/separated and diagonal | Derive true target proper/separated, branch/collision ramification and length-two jet structure | M |
| S3/S4 | Descend true original universal finite-flat double divisor D and Cartier ideal | M |
| M1–M4 | Actual positive smooth Green O(p), canonical normalized Bergman/Hodge area, theta/insertion norm | M |
| R1–R4 | Horizontal/vertical/infinite/principal original arithmetic RR and divisor decomposition | M |
| V1/H1 | Haar/height/Hodge/component intersection/effectivity | M |
| N1/N2 | Mumford/Noether same-section and elliptic η/δ/Quillen | M |
| Z1–Z4 | Original arithmetic effective divisor/H⁰-unit class zeta pole | M |
| D1–D3 | Faltings 2021 moving semistable/plumbing Green, period and δ | M |

**Next iteration:** use pinned IsFinite Zariski-local-on-target instance and the true quotient target open cover \`i_U:Q_U→𝒬_glued\`. On each target restriction \`q ∣_ i_U.opensRange\`, identify the corresponding actual original source/target restriction schemes with B_U,Q_U via the **cartesian square** just sourced; transfer finite q_U using stability under isomorphisms/pullbacks; apply \`IsZariskiLocalAtTarget.of_iSup_eq_top\`. Do not infer q finite merely from its surjectivity.

**Acceptance:** source and updated gap list committed on same existing Faltings branch, no Lean/Lake/CI or axiom certification; Parshin unchanged.


## Iteration 72 — SAME global original q is FINITE via actual cartesian local quotient charts (U)

**Starting head:** \`48e73ae53706aa0996aeed581260e6018de6fa9f\`.
**Source commit:** \`6d0573d826ac48ae46fd43a8eb97c6aa6d75a95d\`.
**New module:** \`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricFinite.lean\`.

### Backward bisection and original geometry amendment

Iteration 71 constructs an ACTUAL cartesian square of the original global q:B→𝒬_glued along each quotient colimit chart i_U:Q_U→𝒬_glued, identifying its source with the SAME original affine product B_U. Merely knowing local q_U is finite without constructing this identification is **insufficient** to conclude q finite, because q might have extra components above some target open.

This iteration adds the exact finite-morphism transfer:
1. The previously sourced original quotient chart open immersions i_U jointly cover **all scheme points** of 𝒬_glued. The source proves the literal Zariski-open equality \`⨆_U i_U.opensRange=⊤\` via the pinned locally directed quotient colimit \`Scheme.IsLocallyDirected.ι_jointly_surjective\`.
2. For each original affine U, let \`W=i_U.opensRange\`. From iteration 70/71 the SAME global q has \`q⁻¹W=j_U.opensRange\` as actual scheme opens, and \`j_U≫q=q_U≫i_U\` AS SCHEME MORPHISMS. Construct the true source scheme iso \`eX:B_U≅(q⁻¹W).toScheme\` via \`IsOpenImmersion.isoOfRangeEq\` of actual j_U and the open inclusion; construct the target iso \`eY:Q_U≅W.toScheme\` via the pinned \`i_U.isoOpensRange\`.
3. Prove the **ARROW** isomorphism \`Arrow.mk q_U ≅ Arrow.mk (q∣_W)\` by checking \`eX.hom≫(q∣_W)=q_U≫eY.hom\` after cancelling the genuine target open immersion W.ι and using the exact original global q chart equation. This is stronger than a diagram of underlying point sets.
4. Reuse the genuine original **local** \`IsFinite q_U\` producer from iteration 20 under the SAME smoothness hypothesis \`hSmooth:SmoothOfRelativeDimension 1 (genericFibreMap C)\`. Transfer finiteness through the actual arrow isomorphism using pinned \`MorphismProperty.arrow_mk_iso_iff @IsFinite\`.
5. Apply pinned \`IsZariskiLocalAtTarget.of_iSup_eq_top (P:=@IsFinite)\` to the quotient chart open cover \`⨆_U i_U.opensRange=⊤\`. This yields an actual source-level theorem
\[
\boxed{\operatorname{IsFinite}
  \bigl(q:B=X_{\mathbf C}\times_{\mathbf C}X_{\mathbf C}
       \to{\mathcal Q}_{\rm glued}\bigr)}
\]
for the SAME original global q and the explicitly stated original smoothness hypothesis.

This is a genuine proposed **finite global morphism**, not a shortcut from surjectivity. It remains U (uncompiled); no Lean kernel or axiom acceptance is asserted. Target separatedness/properness requires further genuine geometric work, and global quotient universality into arbitrary nonaffine schemes remains a separate mathematical question.

### Remaining gaps after iteration 72

| ID | Exact first remaining producer | State |
|---|---|---|
| G-0 | Lean/parser/elaboration/kernel/axiom certification of all original symmetric q sources 9–72, notably global colimit/cartesian/local q finite | U, no check |
| J-0/I-0 | Original point first-jet and original two-point short exact insertion filtration | Independent narrow source-bound P only |
| I-1 | Original product-ideal collision/length-two H¹, Čech/S6 derived, graded determinant/metric | M |
| S1c–S2b | Original ordered-pair affine atlas, real finite q_U, nested/localized invariant quotient open transitions and overlaps | U 17–55 |
| S2c global q | Actual scheme colimits, global q, chart normalization, surjectivity and swap invariance | U 56–63 |
| S2c affine universal | Genuine fixed-ring equalizer, local and global affine-target factor uniqueness | U 64–69 |
| S2c chart saturation/cartesian | Actual q⁻¹ target chart open W_U and true q_U/j_U/i_U/q cartesian square | U 70–71 |
| **S2c GLOBAL finiteness** | True q finite via target-open chart cover and local IsFinite q_U transfer across actual arrow isomorphisms | **U iteration 72** |
| **S2c arbitrary-target categorical quotient** | **Extend unique factorization to all schemes Y, not just affine targets. Show preimages of affine target opens are saturated under actual q; descend these to target quotient opens with correct scheme structure, then glue local factors using the genuine effective target open cover.** | **M — first next categorical leaf** |
| S2c target separated/proper | Establish original target separatedness/properness and true relative properness of q where needed; this does not follow from q finite and B proper without correct base geometry | M |
| S2c original diagonal/branch | Derive scheme-theoretic ramified diagonal and length-two collision/jet fibre comparison | M |
| S3/S4 | Descend the ACTUAL finite-flat original universal double and Cartier ideal into an effective universal degree-two divisor on the symmetric target | M |
| M1–M4 | Global smooth Green O(p), normalized Bergman/Hodge area, theta and metric insertion | M |
| R1–R4 | Original horizontal/vertical/infinite/principal arithmetic RR and principal generation | M |
| V1/H1 | Haar/height/Hodge/intersection/positivity endpoints | M |
| N1/N2 | Global Mumford/Noether/elliptic η/δ/Quillen | M |
| Z1–Z4 | Original effective divisor/H⁰-unit zeta class pole and covers | M |
| D1–D3 | Faltings 2021 real semistable/plumbing Green/period/δ | M |

**Next bisection:** two separable frontiers. **Categorical:** for an arbitrary scheme target Y, pullback any affine target open V⊆Y along a τ_B-invariant f:B→Y and prove it is a saturated original q-open; then construct the corresponding quotient open and show f descends there by the true affine-target factorization. Glue these local maps, certify uniqueness. **Geometry:** derive separatedness/properness and the actual original diagonal ramification/length-two universal Cartier divisor using the now source-constructed finite q. Neither frontier is solved merely by global affine-target universality plus finite q.

**Acceptance:** source+updated gap list committed to the existing Faltings branch, no Lean/Lake/CI/parser/kernel/axiom receipt, no new branch, Parshin unchanged.


### Post-iteration-72 static source audit and current acceptance boundary

**Audited HEAD before this note:** \`07b9a776dc3108d871308b9f5f3b02a75a78650d\`; branch tree **7,588 tracked entries**. The nine new original-symmetric/ordered quotient Lean files authored in iterations **64–72** contain **29 named theorem/definition declarations** (4,4,2,2,5,5,1,3,3 by iteration). Repository source/tree inspection confirms:
- all their direct \`RequestProject.*\` imports resolve to extant current-branch files;
- no import cycles among those nine new modules;
- no literal declaration-level \`sorry\`, \`admit\` or \`axiom\` in any of the nine;
- balanced Lean block-comment delimiters, and all nine close the expected namespace;
- the cumulative bisection ledger has **uninterrupted separate entries 9–72**, including a remaining-gap table for each of iterations 64–72.

**This is strictly a static/import/lexical audit.** No Lean parser, elaborator, tactic interpreter, Lake build, Lean kernel, \`#print axioms\`, CI or source-bound acceptance check was performed for iterations 64–72, and their 29 declarations remain U source candidates. The new global affine categorical factor and global finite q are *not certified theorems*; the source-level arguments depend on earlier uncompiled original scheme colimit and saturation modules. Do not propagate this status to the separately reported narrow checked first-jet/insertion producers.

**First missing geometric/categorical frontier:** arbitrary (nonaffine) target scheme quotient universality for the SAME q:B→𝒬_glued, requiring saturated target-open descent and sheaf gluing. Independently, separatedness/properness of 𝒬_glued, actual original diagonal/collision ramification and descent of the genuine finite-flat universal Cartier double remain M. No source in iterations 64–72 claims to have completed Faltings's 1984 RR, global metric construction, or 2021 degeneration formulae.
