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
