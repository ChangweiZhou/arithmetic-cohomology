# Faltings reverse bisection — gap 5, iteration 78 (2026-10-13)

Branch `codex/faltings-branch`. The requested work order is **5 → 4 → 3 → 2 → 1**.

## Gap 5 is split at the actual original theorem endpoints

F5-RR: Theorem 3 requires three geometric Euler-characteristic increments
(horizontal, vertical, infinite), true divisor generation and principal
invariance. It does not require Noether to supply its base χ(O).

F5-Noether: Theorems 6–7 require one global intrinsic Mumford section,
its exact finite-node orders and archimedean metric/δ/η normalization.
Existing standard-node length formulas are local only.

F5-zeta: Theorems 8–9 require the actual effective-divisor/section-unit
classification, original fixed-class Green series residue, uniform
Hodge/Jensen bounds and finite-cover geometry. The rank-one ideal-class
pole is not a substitute.

F5-degeneration: the separate 2021 paper requires an actual moving
semistable/plumbing family with global periods and Green/δ limits.

### Iteration 78 — concrete first RR leaf

The original finite horizontal Cartier `E.D` had its fibre kernel
established on `Γ(E.D,⊤)`, but the original local intersection length
is a stalk calculation. Rather than assuming its stalk kernel equality,
`RequestProject/Faltings/Calculus/ForwardVerticalAffineOpenKernel.lean`
now proves an exact **actual original scheme** kernel on **every affine
open** `U∈E.D.affineOpens` at a true number-field closed prime v, by
instantiating the already-established ring pushout theorem to the genuine
scheme pullback `U×_{Spec O_K} Spec κ(v)`. It constructs the actual
quotient/fibre-section ring equivalence.

The first remaining vertical leaf is the faithful compatibility of
these true affine-open kernel descriptions under their restriction to
neighbourhoods and stalk localization; then identify the **surface**
vertical ideal under the original horizontal immersion with that stalk
kernel (the previously isolated
`originalHorizontalVertical_kernelBaseChangeCondition`). This will
yield finite local length via existing `ForwardVerticalFibreStalkArtinian`.

### Gap ledger after iteration 78

| Order | Gap | State |
|---|---|---|
| **5** | Original affine-open vertical fibre kernel and quotient at every U | **U, new source** |
| **5** | Affine→original stalk kernel; actual horizontal/vertical increment | **M, immediate leaf** |
| **5** | Other RR increments; Noether; original divisor zeta; 2021 degeneration | **M** |
| 4 | Smooth Green O(p); H¹ determinant, theta metric insertion | **M** |
| 3 | Descended original universal degree-two Cartier divisor | **M** |
| 2 | Scheme-morphism gluing / categorical quotient | **M** |
| 1 | Sheaf descent on arbitrary quotient/target affine opens | **M** |

**Acceptance:** sources are uncompiled U, no new axiom or replacement
of the original surface geometry. No Lean/Lake/CI/kernel/axiom receipt
and no completed Faltings major theorem are claimed.
