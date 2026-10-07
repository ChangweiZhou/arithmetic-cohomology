# Audit of the proposed global Prym mechanisms

The supplied retrospective contains useful candidates, but it overstates which
geometric producers have been proved. This iteration tests its specific
inferences against the current repository and primary sources. It preserves the
frozen SeparatingRR and CorrelatedPacket snapshots and does not prove a new
geometric realization, modular isometry, root-stack construction, or height bound.

## Modular section: useful presentation, equivalent remaining cost

The smooth weight equality `2*441=49*18=882` is correct. It does not identify
stable lines or metrics. `raw_modular_one_node_mismatch` derives the
**torsion-safe** equation

    4 (2 H63 - 49 chiLine) = -312 delta0

from the existing individual tame one-node class inputs and actual label census.
The rational mismatch is `-78 delta0` when division is justified. Ordinary
separating inputs give the separately proved mismatch `-126 delta1`; neither boundary can be erased by
matching 882.

The primary comparison identifies primitive chi18 with the squared Petri
section times the squared discriminant section under an extending Mumford map.
Thus it repackages the Petri section rather than supplying a new estimate.
It also vanishes on the smooth hyperelliptic locus, so it is not a nonzero scalar
section on every smooth genus-three fiber.
See [de Jong, sections 8–9](https://arxiv.org/pdf/1711.02990).
The normalization of the modular metric is still a producer; the primitive
factor and algebraic/analytic normalization must not be silently dropped.

For the fully corrected integral object C, `ModularComparison.lean` constructs
actual metrized fractional-ideal models and comparison lines

    Echi = C (chiLine^294 Delta^-756)^-1,
    EP   = C (P^588 Delta^-168)^-1,
    S    = chiLine (P^2 Delta^2)^-1.

Their actual tensor degrees give `deg Echi = deg EP - 294 deg S`.
No isometry is inferred. With one nonzero common modular section and its supplied
finite order `2 interior + 2 D0 + 6 D1`, the precise equivalent section estimate is

    deg C <= 1008(D0+D1)+441 H
    iff interior - (1/2) infiniteLogNorm(chi) + deg Echi/588
          <= 2 D0 + (3/4) H.

This retains the interior and complete metric/integral discrepancy. The universal
constant U retained by CorrelatedPacket is included in Echi until a compatible
metric comparison explicitly separates it. No arithmetic degree is set to zero
from equality of algebraic classes.

## Theta-product hypothesis: two concrete exclusion tests

The cited [Freitag–Salvati Manni paper](https://arxiv.org/abs/1606.04468)
concerns the genus-three theta-constant embedding at level (4,8), not the product
of integrated twisted partitions. In [Wentworth, equation (1.3)](https://arxiv.org/pdf/1008.2914),
theta is evaluated at a moving Abel–Jacobi argument and accompanied by Green
and evaluation factors. Product identities for constants do not automatically
simplify products of these integrals.

`ThetaObstruction.lean` proves that the actual repository normalized partition
formula, with positive supplied factors, cannot equal a positive integer power
of a vanishing modular scalar times a finite factor. Applied to a smooth
hyperelliptic fiber, this is conditional on the actual nonspecial partition
interpretation and modular-zero producer. It is not a construction of that
fiber in Lean. It does not exclude compensating singular factors or claim that
no all-root identity exists.

`LogRigidity.lean` proves uniqueness of **both** coefficients of a linear/log
expansion on a nontrivial degeneration filter. Consequently the existing
separating expansion

    log Q = -(8/3)L + (30/7)log L + O(1)

cannot equal a constant linear combination of supplied modular, bounded period
and bicanonical-partition logs whose expansions have zero log L coefficient.
Any surviving identity must retain an extra factor supplying that coefficient.
This is stronger than merely comparing the leading linear term; all geometric
asymptotic inputs remain explicit.

## All-root averaging: labels alone do not determine extension costs

`Averaging.lean` computes the literal group `(Z/2)^6`: its 63 nonzero labels sum
to zero, while the real 0/1 lift of one coordinate has sum 32. The lift is
**nonadditive**, not an R-valued bilinear pairing on the torsion group.
A separate theorem proves that genuine square-trivial roots under an actual
bi-additive pairing into a torsion-free group have zero self-pairings individually.
A real quadratic example has vector sum zero but squared sum six, showing the
role of cross terms.

CorrelatedPacket already performs the tame one-node vertical averaging from
individual geometric class and ramification pullback inputs. It does not follow
merely from the sum of generic root labels. Moreover its general Veta is the
pairing `<omega tensor eta, eta>`, with the mixed term retained; a pure
self-pairing is only an appropriate boundary-class specialization. Arithmetic
metrics, full boundary and residue-characteristic-two producers remain open.

## Full Plucker vector: correct object, missing bound

All minors are coordinates of one exterior-power morphism. This removes the
logical error of choosing unrelated local vectors, once an actual global bundle
map, lattices and metric are constructed. It does not bound its height, prove a
quotient-slope estimate, or construct the geometric map across every boundary.
It is not equivalent to the already-refuted unrestricted kernel estimate.

The displayed weighted sum needs an orthogonal source frame or diagonal
cometric. General cometrics have mixed terms. `GramCrossTerms.lean` constructs
an actual positive non-diagonal complex cometric for which the Gram determinant
is `13/4`, while the diagonal-only weighted minor mass is `9/4`. The existing
weighted Cauchy–Binet theorem remains valid in its stated diagonal scope.

## Curvature and current priorities

Algebraic class cancellation does not imply curvature zero for arbitrary
metrics. `MetricFlatnessToy.lean` checks a positive scalar metric
`exp(-(x^2+y^2))` whose log has coordinate Laplacian `-4`. This is a toy on
a trivial line, not a constructed Chern form or Quillen metric. Compatible metrized RR might prove flatness of the tuned Quillen comparison;
that requires the actual metric theorem. Hodge/L2 comparison additionally retains
torsion potential. A maximum-principle argument requires the appropriate sign,
global scalar/trivialization and uniform extension at all boundary intersections.
A finite list of generic one-node or fixed-ray estimates does not supply this.

The useful next work is an actual primitive modular/Mumford metric adapter,
explicit theta correction factors satisfying the zero and logarithmic tests,
and geometric root-stack/norm-down and full Plucker-map producers. These should
be tested on smooth hyperelliptic fibers and higher-codimension boundary strata.
The existing arithmetic and matrix consumers make the obligations precise;
they do not close them. “Only the global section remains” is too strong while
these geometric/analytic producers are still supplied inputs.

## Verification

The adjacent validation manifest records the new source counts, full build,
fresh named axiom receipts and source gate. No custom axiom or admitted theorem
is used. The tests are algebraic/analytic consumers and finite countermodels,
not counterexamples to a proposed theorem about actual Prym Hodge geometry.

The final six-module package contains **31 theorems, 10 definitions and one
abbreviation**. Focused compilation passed **3559 jobs**; the full repository
build passed **9051 jobs**. A separate fresh Lean run returned all **42/42**
named axiom receipts, using only the allowed foundational axioms. The static
source gate passed across **1025** files. There are no warnings from the new
package. Both prior frozen manifests still match: **15** SeparatingRR and **24**
CorrelatedPacket source/report/config/log hashes. No commit or push was made.
