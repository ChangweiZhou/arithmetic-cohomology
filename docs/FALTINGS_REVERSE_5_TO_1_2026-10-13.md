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


## Iteration 79 — gap 4 (reverse order): genuine pole coefficient uniqueness

After gap 5's original affine-open vertical-fibre kernel, proceed to the
earlier Faltings metric obstacle. The source already has:
- intrinsic original O(p) Green norm on all off-pole point fibres;
- a true positive smooth Cartesian-pole coefficient from the original
  global normalized Green regular part;
- agreement of the two norms for every vector on a punctured pole chart;
- same-principal equation-change coherence.

**New module:** `RequestProject/Archimedean/ComplexFibreOriginalGreenPoleCoefficientUniqueness.lean`.

**First bisection:** if two continuous Hermitian frame coefficients agree
on a punctured genuine complex chart around the pole, equality of
their pole values follows from limits through the punctured-neighborhood
filter. The new source establishes this uniqueness principle with the
pinned Hausdorff limit uniqueness theorem.

**Original specialization:** the second coefficient is not a chosen
scalar: it is `complexFibreOriginalGreenPointCoefficient` derived from
the global normalized Green. Its continuity at z=0 follows from
`complexFibreOriginalGreenCanonicalSection_smooth_near_pole`.
Consequently a second continuous coefficient agreeing with the
true off-pole Green coefficient cannot have a different pole value.

**Gap-4 remaining:** produce the entire genuine smooth Hermitian
line-bundle atlas, prove arbitrary Cartier-neighborhood overlap laws
on the actual original complex fibre, identify the chosen area with
Faltings's canonical Bergman/Hodge area, and attach the original
two-degree determinant insertion and theta descent. Pointwise Hermitian
cores and this pole uniqueness are not yet such an atlas.

**Gap-5 remaining:** original affine→stalk vertical kernel and all
the terminal RR/Noether/zeta/2021 hypotheses listed above.

**Next work order:** gap 3 (actual universal length-two Cartier descent),
then gap 2 (nonaffine scheme quotient gluing), then gap 1 (local
structure-sheaf descent). They remain open.

**Validation:** source-only U, no Lean/Lake/CI/kernel; no arbitrary
new metric or axiom was introduced.


## Iteration 80 — gap 3: the ACTUAL original universal double over Q

The existing geometry has the ORIGINAL ordered
`D₂=V(ker(s₁)ker(s₂)) ⊂ T=X_ℂ×B` for
`B=X_ℂ×_ℂ X_ℂ`, a genuine finite-flat degree-two
`d:D₂→B` (source U), the actual involution `τ_D`, and
its cartesian compatibility with the true base swap `τ_B`.
The existing glued quotient q:B→Q is finite, surjective and
swap invariant at source under the original smoothness.

**First reverse missing edge:** the original family must carry
a REAL, scheme-theoretic map to that same Q and be invariant
under the original involution. This is not supplied by the
topological orbit quotient alone.

New source
`ComplexFibreOriginalOrderedDoubleToSymmetric.lean`:
construct `h=d≫q:D₂→Q`, derive `τ_D≫h=h` as a literal
scheme-morphism equality from the original cartesian swap,
and derive `IsFinite h` from the actual two finite factors.
Both genuine tautological sections `j₁,j₂:B→D₂` are
proved to compose with h to the same q:B→Q, including collision.

**Gap-3 remaining:** this map D₂→Q is generally finite
of generic rank FOUR, not itself the descended universal
degree-two divisor. Construct the quotient of the actual
D₂ by τ_D over Q and its canonical closed immersion into
`X_ℂ×Q`, identify its inverse image under q with the original
product Cartier ideal scheme (including nilpotent diagonal),
and prove effective Cartier plus finite-flat RANK TWO on Q.
Do not incorrectly identify the four-to-one composite with
the desired descended rank-two map, and do not postulate
faithfully flat q without proof.

Gap 4's global metric atlas remains M; gap 5's terminal
theorems remain M. Next, gap 2: scheme-map coequalizer
gluing; then gap 1: local structure-sheaf descent.

**Validation:** source-only U; no Lean/Lake/CI/kernel.
