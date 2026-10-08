# Mixed two-node genus-three calculation

This iteration formalizes the supplied 2026-10-08 research handoff on the
existing `codex/parshin-ramification` checkout. The preceding M12 phase was
pushed as `52df45f7004f50f3be1dc897e2b0605b3bb0f789` before new mixed-node
Lean sources were written. The mathematical source and Python verifier are
preserved beside this file with SHA-256 hashes.

## Finite results

The implementation constructs the actual 24-vertex, 96-edge polarized graph,
proves connectivity, genus 129, canonical weights, and the degree-64 harmonic
projection. For the two loop darts, four of the eight parallel edges project
forward and four backward. This orientation is necessary for harmonicity.

The Green entries are explicit functions, not fields containing a solved
Poisson equation. Their symmetry, zero counting mass and actual Laplacian
identities are proved. Subtracting columns constructs all unit-charge
solutions. Effective resistances agree with the variational minimum energy.
Ordered theta, edge-interpolation tau, reference independence, epsilon and
all boundary values follow from those solutions. The supplied numerical
pseudoinverse checks are independent diagnostics, not Lean proof inputs.

The mixed defect is

\[
T=-\frac{8(891x^2+4088xy+2856y^2)}{129(x+4y)}.
\]

For positive x,y it is strictly less than
`-(1904/43)*(x+y)`. The coefficient `1904/43` is optimal on the open positive
cone: the proof constructs a positive-length counterexample for every
larger proposed coefficient. The interaction term is positive, so the two
boundary defects cannot simply be added.

Explicit invariant Laplacian blocks, decomposition of every vertex function,
and the positive odd uniform quadratic form are checked. The finite
contraction maps recover the genus-49 banana vertices and genus-17 separating
vertices. These maps concern polarized networks, not contractions of curves.

Signed Walsh edge chains connect the character labels to actual incidence.
The loop chain uses the complementary sheet character because exchanging
sheets reverses its chosen orientation. Coefficient kernels are classified
as zero spaces, lines or planes; their dimensions are finranks of actual
submodules. They embed injectively into actual graph cycles. Nontrivial
rank counts are 9,36,18, and the rank sum is 72. Their identification with
isotypic homology of an algebraic cover is a separate geometric obligation.

## Conditional analytic and RR results

The existing intrinsic Arakelov consumer is instantiated with genus 3,
b1=1 on the base and genus 129,b1=73 on the cover. Positive normalized period
Gram limits, continuous remainder extensions and Quillen comparison
identities remain explicit inputs. It yields delta defect coefficient T
with log-log coefficient -54, and Quillen defect coefficient T/12 with
zero log-log term.

From the individual extending metrized RR relations, the 32 loop-ramified
vertical terms and bounded individual RR errors, the target, root-sum,
sector-sum and raw/vertical-corrected profiles are derived. The full
correlated `nodeCorrectedCost` retains every error and cancels them by the
exact RR identities; this version does not require bounded individual
errors. Its coefficient is `(31*x-60*y)/108`.

Subtracting independently realized intrinsic and sector profiles yields the
candidate anomaly `T/12+4*x`, strictly negative. This subtraction constructs
no intrinsic-to-sector determinant isometry.

At (x,y)=(2,1), T is negative but the corrected cost coefficient is 1/54.
At (2,2) it is -29/54. Lean therefore disproves the direct implication from
negative graph defect to nonpositive corrected packet coefficient. This is
not a counterexample to an independent arithmetic BMY theorem.

## Remaining inputs

| Obligation | Status |
|---|---|
| Explicit finite graph and its electrical formulas | Proved in Lean |
| Signed finite incidence-sector dimensions and census | Proved in Lean |
| Algebraic genus-three family and maximal mod-2 admissible cover | Not constructed |
| Actual deck action and equivariant stable Hodge/period realization | Not constructed |
| Intrinsic cover period limits and Quillen comparisons | Explicit standard/geometric inputs |
| Individual metrized DRR identities and vertical-model normalization | Explicit inputs |
| Bounded RR errors and integral lattices, especially at 2 | Required for bounded-error profiles; not constructed |
| Intrinsic-to-sector metrized determinant isometry | Not constructed |
| Identification of continuous metric-graph invariants with these edge formulas | Standard interpretation; not constructed as a global metric graph object |
| Global arithmetic genus-three BMY inequality | Not proved |

`36 log L` and `108 log L` are conditional Hodge and symmetric-square
predictions from the rank sum, not period-metric theorems proved by a census.
See `VERIFICATION.json` and `KERNEL_AUDIT.log` for final check evidence.

## Final verification

The exhaustive audit checked 681 declarations in 18 implementation
modules, with only `propext`, `Classical.choice`, `Quot.sound`. The frozen shared
full Lake build passed 9,644 jobs; the source guard scanned 1,618
Lean files. Proof/configuration hashes and compiler-chain hashes remained
unchanged. The shared build includes the published DRR insertion checkpoint
`8f48700`, whose 155-declaration audit and import-closure hashes were also
verified against the frozen checkout. No new axioms, `sorry` or unsafe native
decision proof shortcuts were introduced.
