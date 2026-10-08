# Root approximation and fixed-pencil slopes

This iteration separates three statements: deterministic polynomial/root
estimates, deductions conditional on Roth, and deductions conditional on
actual arithmetic and metric realization. It does not prove an inequality
on the whole genus-three moduli space.

## Proof scope

`Proximity` derives a positive uniform separation radius from finitely many
distinct metric roots. At most one root can be close to a parameter. Individual
distance bounds of exponent kappa therefore give a product bound with the same
exponent, rather than the degree times kappa. Uniform constants are derived
from finiteness, and taking logarithms gives the section proximity estimate.

`Approximation` works with the actual primitive numerator and positive
denominator of a rational number. It proves the denominator-to-radial-height
comparison, rational-root exponent-one estimates, nonreal-root imaginary-part
estimates, and algebraicity/reducedness of the actual boundary polynomial's
26 complex roots. The real irrational-root estimate consumes the explicit
proposition `Atlas.RothTheorem`; that proposition is not proved or declared as
an axiom.

`ActualProximity` factors the actual polynomial over its actual complex roots.
On a bounded affine chart it applies finite root separation and the individual
root estimates. Outside a radius containing all roots, it proves a fixed
positive lower bound for the normalized polynomial using its nonzero leading
coefficient. Thus the global normalized-polynomial proximity theorem assumes
Roth alone, without an assumed final proximity estimate, assumed factorization
or projective-distance comparison. Nonzero-section rational parameters are
the domain.

`Endpoints` proves unconditional height/proximity estimates for the actual
integer tail and norm-positive Pell sequence. `RationalParameters` constructs
the primitive-coordinate parameter space and its height filter, proves that
both sequences are cofinal, and proves their proximity rates 0 and 2.
Infinity is one bounded-height point; it does not affect these endpoints.

The raw proximity has a fixed global lower bound obtained from the actual
polynomial on the compact unit circle. A single constant shifts it to a
normalized proximity at least one. This avoids artificial singularities of
log L in the smooth parameter region and leaves both proximity rates unchanged.

`Slopes` proves strict monotonicity of

    f(t) = (10 - (2/9)t)/(26 - t),    t < 26,

and its endpoints 5/13 and 43/108. Bounded independent errors in D and W, a
bounded-below proximity and the exponent-2-plus-epsilon budget for every positive
epsilon imply the eventual ratio bounds and the liminf/limsup range. Cofinal
proximity witnesses imply the exact height-filter endpoints; their final W/D
limits are deductions, not hypotheses.

`Closure` derives W's expansion from numerical arithmetic Noether and the
independent finite-boundary, Hodge and delta comparisons. `ActualClosure`
identifies primitive coordinates with canonical rational coordinates and
transports the proved actual Roth application. Its final sharp-endpoint theorem
therefore has only Roth and the displayed arithmetic/metric realization inputs:

    liminf W/D = 5/13,    limsup W/D = 43/108.

It never assumes a final W bound, final ratio estimate, global proximity budget
or endpoint witness.

## Generic pencil numerical criterion

`Pencil` proves from the explicit surface Euler and Noether numerical identities

    a = chi + (g-1),
    N = c2 + 4(g-1),
    12 chi = K2 + c2

that

    N - 3a = g-1 + (3c2-K2)/4.

The separate numerical input K2 <= 3c2 implies N >= 3a+g-1. This is not a
formal construction of a surface or a proof of classical Miyaoka--Yau.

Correlated Hodge/delta expansions and numerical arithmetic Noether imply

    W = (12a-N)H - ((g-1)/(3g))L + O(1).

For genus three, the surface budget and one proximity estimate
L <= (5/2)H+C give the explicit margin

    W <= 3D - (19/18)H + constant.

All comparison errors are retained in the displayed Lean constant. The same
numerical margin is proved for every g >= 3 when L is nonnegative, using the
genus-specific surface budget and node coefficients. These are conditional
fixed-pencil criteria. The common-cover defect sign is not an input.

## Interpretation and limitations

The sharp endpoint requires a bound for every positive epsilon. Roth does not
provide 2H+C, and it does not provide an effective constant. The ordinary
integer tail and Pell path prove attainment; 369 graph samples are unrelated
to this Diophantine step.

For the specific double-conic pencil, the separate `PrymAllRational` package
also derives a weaker 7/3 coefficient from elementary integrality, without
Roth. Consequently Roth sharpens the asymptotic slope description; it is not
needed merely to place this particular pencil below coefficient three under
the same actual realization assumptions.

Classical surface BMY is not automatic for a genus-three fibration. For
example C_3 times P1 has K2=-16 and c2=-8 and violates that numerical input.
The genus-three Chern-number identity counts all nodes, but the simple
nonseparating-node hypothesis is what supplies the reduced boundary divisor
and common 2/9 metric coefficient in the proposed geometric application.
Separating or simultaneous degenerations require different producers.

The remaining independent foundations are Roth itself; the actual stable
arithmetic model and finite integral comparisons; the actual Hodge/delta
uniform expansions; and numerical arithmetic Noether for those same objects.
The code does not prove these foundations by quoting papers. A kernel audit
does not discharge hypotheses appearing in theorem types.

The common-cover route controls a different contribution. Its graph defect
does not supply the missing multiplication-kernel, lattice-index or intrinsic
metric comparisons. No whole-M3 arithmetic inequality follows from either
this fixed-pencil criterion or graph-defect negativity alone.

## Primary-source audit

[Roth's original paper, printed page 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/EFB89E2873019B246F004FAA06E05A7F/S0025579300000644a.pdf/div-class-title-rational-approximations-to-algebraic-numbers-div.pdf)
states the irrational algebraic approximation exponent theorem. Absorbing
finitely many exceptions gives the positive constants in the explicit
`Atlas.RothTheorem` interface. This literature check is not a Lean proof.

[De Jong, equations (1.4)-(1.8) and Theorem 1.4(a)](https://arxiv.org/pdf/1511.06567)
supplies the one-nonseparating-node coefficients and the metric comparison
motivation. The source's loglog cancellation is reflected in the numerical
Noether deduction; the actual analytic producers remain assumptions.

[Yau's original Theorem 4, page 1798](https://www.pnas.org/doi/pdf/10.1073/pnas.74.5.1798)
assumes ample canonical bundle. The code retains the numerical surface
inequality explicitly instead of inferring it solely from the existence of
a fibration.

## Verification

The focused kernel gate passed 3475 jobs and checked all 150 declarations
of the nine implementation modules, including private/generated declarations.
The complete transitive axiom set is `propext`, `Quot.sound`, `Classical.choice`.
The entry point and audit bring this iteration to eleven Lean files.

The joint ordinary default-target `lake --no-cache build` passed 9481 jobs,
including the independently developed `PrymAllRational` package. All 1455
project-library Lean sources and three configuration files remained unchanged.
Both packages' exhaustive kernel pass markers occur in the full build log.
The static 1455-file source scan also passed. Valid cache reuse is included;
this is not a clean-from-scratch recompilation claim.

`verification.json` binds these receipts, all owned source hashes and the full
source/configuration fingerprint. `kernel-and-types.log` preserves the principal
theorem types and their remaining assumptions. Earlier manifests are preserved.
