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
