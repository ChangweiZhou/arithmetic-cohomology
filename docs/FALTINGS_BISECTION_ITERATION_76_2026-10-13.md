# Faltings iteration 76 — GLOBAL original quotient fibre orbits and nonaffine target-open descent

**2026-10-13**. Existing `codex/faltings-branch`. No new branch.
Reverse endpoint: the true global categorical quotient of the original
ordered-pair scheme by transposition, followed by the original universal
finite-flat degree-two Cartier divisor descent needed for determinant RR.

## Reverse dependency now sourced

New source
`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricFibreOrbit.lean`:

1. **Global point-orbit theorem:** For all original scheme points
   `x,y∈B=X_C×_ℂX_C` with `q(x)=q(y)`,
   `x=y` or `x=τ_B(y)`. We use the genuine quotient target chart
   cover to place the common image in `Q_U`. The iteration-70/71
   **exact original q-preimage/cartesian chart equality** places both
   x,y in one **actual** B_U. Injectivity of the true quotient
   chart open immersion `i_U` gives equality under the actual q_U.
   Iteration-75's prime-spectrum orbit proof and original scheme
   chart-swap naturality then give the global conclusion.
2. **Global swap-invariant open saturation:** On the same global q,
   every τ_B-invariant original open satisfies `q^{-1}(q(O))=O`.
3. **Actual quotient Zariski-open descent:** Using iteration-73
   topological quotient, the *same* O is pulled back from a real open
   V of the glued quotient target, for the original smoothness
   assumption needed in the source-level finite q.
4. **Arbitrary nonaffine target-open descent:** For every *actual*
   scheme target Y, invariant morphism `f:B→Y`, and Zariski open
   `V⊆Y`, the true `f^{-1}(V)` descends to a true open in Q.

This is substantially stronger than previous affine-only factor maps:
it identifies the precise topological descent mechanism for ALL
nonaffine target opens. It is **not** a ringed-space map, since
regular-section and localization compatibilities on the descended
quotient opens remain unproved.

## Remaining gaps after iteration 76

| ID | Exact remaining missing producer | State |
| --- | --- | --- |
| G0 | 9–76 source parser/elaboration/kernel and axiom certification | **U**, no Lean/Lake/CI |
| S2c-top/orbit | Same q finite, surjective, quotient topology; local+global q fibres precisely swap orbits | **U 72–76** |
| S2c-open | Every original swap-invariant open descends to Q; every nonaffine Y target affine-open preimage descends | **U-76** |
| **S2c-sheaf** | **First next leaf: identify regular functions over the descended opens using actual invariant localizations of Γ(B_U,O), then construct genuine Q-open→target affine scheme maps.** | **M** |
| S2c-glue | Actual scheme morphism factorization on a nonaffine target open cover, cocycles and uniqueness of the global coequalizer | M |
| S2c-target | Real quotient separatedness/properness, original branch/collision diagonal | M |
| S3/S4 | Descend actual ordered universal finite-flat Cartier double along q to Q, twisted restriction sequences | M |
| I1–I4 | Collision jet, original Čech/S6 H¹ insertion, determinant metric, adjacent swap, theta | M |
| M1–M4 | Actual smooth Green O(p), canonical Bergman/normalized Hodge area, metric descent | M |
| R1–R4 | True horizontal/vertical/infinite/principal arithmetic RR; divisor generation | M |
| V/H | Genuine Haar/height/component intersections/effectivity | M |
| N1/N2 | Original global Mumford/Noether same-section and Quillen η/δ | M |
| Z1–Z4 | Original effective divisors and H⁰-unit classes, positive pole and covers | M |
| D1–D3 | 2021 semistable/plumbing Green, period and δ degeneration | M |

**Proof boundary:** all new symmetric/global q and open-descent
declarations remain source-only **U**, not kernel-accepted or
certified. We did not run Lean/Lake/CI, did not change Parshin and
did not claim Faltings 1984/2021 globally formalized.
