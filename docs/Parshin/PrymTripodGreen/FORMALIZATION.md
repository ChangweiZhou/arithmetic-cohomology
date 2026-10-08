# Actual Green solution for the genus-three tripod cover network

This iteration closes a finite-network gap in the common-cover approach to
genus-three arithmetic BMY. The earlier `PrymCoverDiagnostics` package proved
a sharp sum-of-squares inequality for a closed rational expression. It did
not identify that expression with the Poisson, resistance, theta and tau
calculations of its explicit 112-vertex network. The present package supplies
that identification, for every positive length vector, from the actual edge
incidence. It reuses the earlier polynomial certificate rather than assuming
its value as a network invariant.

The Lean umbrella is `RequestProject/Parshin/PrymTripodGreen.lean`.
All definitions and theorems are in `ArithCoh.Parshin.PrymTripodGreen`.
No algebraic curve, integral Prym extension or global height inequality is
constructed by this package.

## Constructed base and cover networks

The base is a star with a genus-zero center and three genus-one leaves. Its
three edge lengths are `ell 0`, `ell 1`, `ell 2`, denoted `a,b,c > 0`.
Every base vertex has canonical weight one; its weighted genus is three.
The earlier explicit cover network has 64 central vertices, 48 tail vertices
and 192 edges. Its first Betti number is 81 and its vertex genus sum is 48,
so its weighted genus is 129.

The actual vertex and edge maps to the base are now constructed. Finite
incidence checks prove local harmonicity, local degree one at centers and
four at tails, and degree 64 over every base vertex. The canonical weight
pulls back with these local degrees. The graph genus formula is checked as
`129 = 64 * (3 - 1) + 1`.

These are statements about the explicit graph. Identifying it with the
degeneration of the geometric maximal mod-two Abel-Jacobi cover remains a
separate geometric construction. `Fin 4` is used as a four-element label
set; no claim that its cyclic addition is the group law of `(F_2)^2` is made.

## Poisson and resistance producer

The four-by-four Walsh sign matrix and its threefold tensor product give
64 orthogonal functions. Orthogonality, completeness and all tail-fiber
averages are proved. A character survives on tail `i` exactly when its
`i`-coordinate label is zero. Eliminating the tails gives the actual reduced
conductance Laplacian

    Lred f(g) = sum_i (f(g) - average_i f(g)) / ell_i.

Its nonconstant character eigenvalues are proved to be

    lambda_k = sum_{i: k_i != 0} 1 / ell_i > 0.

The inverse weights, Fourier reconstruction and an explicit charged tail
lift then solve the full 112-vertex Poisson equation for every zero-total
charge. A unit-current system is constructed; no solved Poisson equation or
resistance table is supplied as a hypothesis.

The symmetric Green kernel has the form

    G(v,w) = (1/64) sum_{k != 0} lambda_k^(-1) phi_k(v) phi_k(w)
             + tailDiagonal(v,w).

Here `phi_k` is harmonic extension from the centers and `tailDiagonal` is
`ell_i/4` on the diagonal of an `i`-tail vertex, zero otherwise. This diagonal
term is essential. The Fourier solution fixes the mean on the 64 centers;
it is not asserted to be the orthogonal pseudoinverse for counting measure
on all 112 vertices.

For every ordered vertex pair, the expression

    r(v,w) = G(v,v) + G(w,w) - 2 G(v,w)

is proved equal to the actual least-energy unit-current resistance using
the existing integration-by-parts and Thomson framework. Its nonnegativity
follows from that energy interpretation. The base Poisson system is also
constructed, rather than substituting its resistance values as inputs.

## Theta and the edge energy for tau

Theta is the ordered sum `sum_{v,w} K(v) K(w) r(v,w)`. There is no extra
factor one-half. The canonical weight sum is 256. The actual Green row and
diagonal sums, together with character cancellation, prove the earlier
closed theta formula.

For an edge of length `ell`, endpoint resistances `A,B` to a reference
vertex and endpoint-to-endpoint resistance `R`, define the polynomial

    A + (B-A)x/ell + x(ell-x)(ell-R)/ell^2.

Lean proves its actual derivative and interval integral of the derivative
squared:

    integral_0^ell (r'(x))^2 dx
       = (B-A)^2/ell + ell/3 * (1-R/ell)^2.

The one-quarter sum of these edge integrals is proved equal to `tripodTau`,
the standard finite edge formula using the solved endpoint resistances.
Walsh Parseval proves the squared-gradient sum, yielding the earlier closed
tau formula and independence from the chosen central reference vertex.

There is a precise remaining foundation: the polynomial must be identified
with the effective resistance on the continuous metrized graph. The package
proves the polynomial calculus and all its network endpoint data; it does
not construct the continuous graph or its admissible measure.

The general-genus electrical epsilon expression used for the cover is

    epsilon_el = (512/129) tau + theta/258.

The base uses `(8/3) tau + theta/6`, giving `(5/3)(a+b+c)`. These coefficients
use the correct genera, three and 129 respectively. Their identification
with admissible epsilon is the standard continuous graph theorem, separate
from the finite calculations proved here. See
[Cinkir, Theorem 2.3 and Lemma 2.1](https://arxiv.org/pdf/1202.4641).

## Sharp actual-network defect

Let `delta` be the actual sum of edge lengths. The cover has
`delta_cover = 64 delta_base`. Define

    T = delta_cover + epsilon_el_cover
        - 64 (delta_base + epsilon_el_base).

`networkDefect_eq_closed` proves that this constructed quantity equals the
previous rational expression. Combining this equality with the previously
proved sum-of-squares certificate gives

    T <= -(1244/43)(a+b+c) < 0

for every `a,b,c > 0`. Positivity of the edge lengths is the only input to
`networkDefect_sharp_upper` and `networkDefect_neg`. No final invariant,
electrical sign estimate or analytic comparison is assumed in these
theorems. The coefficient is sharp: for equal positive lengths `ell`,

    T = -(3732/43) ell = -(1244/43)(ell+ell+ell).

`networkDefect_gap` also identifies the exact difference from the bound:

    T + (1244/43)(a+b+c) = -12 SOS(a,b,c) / (43 D(a,b,c)),
    D(a,b,c) = (a+b)(a+c)(b+c)(ab+ac+bc).

The denominator is positive. `tripodSOS_zero_iff` proves that the SOS
vanishes exactly when `a=b=c`; `networkDefect_sharp_equality_iff` transports
this to the actual network. Thus the equal-length ray is the unique equality
case, and at a fixed total base length it maximizes the electrical defect.

The closed identities also give `tau = (465/128) ell`,
`theta = 56448 ell`, and `epsilon_el = (10028/43) ell`.
The actual-network sharp inequality, rather than only a checked rational
expression, is the substantive new result of this iteration.

## Conditional analytic transfer

`AnalyticTransfer` composes this graph computation with the existing raw
`IntrinsicArakelovInputs`. Those inputs contain delta and Hodge remainder
limits, actual period-Gram functions, and the individual Hodge/Quillen
comparison. Positive normalized Gram limits and `L -> infinity` are supplied.
The matrices have dimensions `3+0` for the base and `48+81` for the cover.
The graph volumes and electrical epsilons are the constructed quantities
above. Final defect profiles or desired signs are not premises.

The resulting deductions, in the ordinary unsquared log-norm convention,
are

    delta_cover - 64 delta_base = T L - 486 log L + O(1),
    logNormQ_cover - 64 logNormQ_base = (T/12) L + O(1).

The Hodge comparison cancels the logarithmic term in the second equation.
For the inverse-sixth power, the arithmetic negative-log contribution has
slope `T/2`, so

    T/12 <= -(311/129)(a+b+c),
    T/2  <= -(622/43)(a+b+c).

The degeneration foundations are consistent with the raw remainder
formulas in [de Jong](https://arxiv.org/pdf/1511.06567). They still require
actual curve/cover, period and compatible regular-frame metric realization.
These conditional deductions neither identify the intrinsic cover Quillen
metric with the character-sector packet metric nor prove the associated
anomaly isometry.

## Consequences for the BMY project

This gives a uniform favorable electrical slope on one entire three-length
boundary cone. It removes the need to assume or numerically sample that
network's final theta, tau or sign. It is a usable finite producer for the
common-cover analytic framework.

It supplies no global kernel-degree lower bound or global partition-ratio
estimate. The intrinsic versus pulled-back metric comparison, determinant
isometries, finite integral lattices (especially at two), continuous
admissible realization and actual geometric degeneration are still needed.
The negative covering slope cannot be added to the previous corrected
one-node packet coefficient `31/108` as an independent saving. All metric
and vertical comparisons must first be identified and retained.

The unequal-length path, one-edge compact-type case and graph-cycle strata
are outside this new package. The previous research note discusses their
potential extensions; this receipt certifies the tripod cone only. No
unconditional genus-three arithmetic BMY, abc or Vojta inequality follows.

## Implementation and verification

The 13 implementation modules are `FourierBasis`, `KronReduction`,
`Conductance`, `SpectralSums`, `GreenSolver`, `Resistance`, `Parseval`,
`EdgeIntegral`, `BaseTripod`, `Theta`, `Tau`, `Results`, and
`AnalyticTransfer`. The umbrella and `KernelAudit` give 15 new Lean files.

The exhaustive audit checks every public, private and generated declaration
owned by those implementation modules with the kernel, and collects all
transitive axioms. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed. Static source scanning, source hashes, compiler identity and the
ordinary full default-target Lake build are recorded in `verification.json`.
The final numerical verification totals are appended after the shared source
freeze and build. No new project axiom or unproved Lean placeholder is used.

Final verification: the exhaustive kernel/dependency audit passed all 392
declarations in the 13 implementation modules. The ordinary full Lake
build passed 9,585 jobs, including the frozen parallel DRR sources. The
static scan passed 1,559 project Lean files. Owned sources stayed
unchanged since their audit; all project sources and Lake configuration
hashes stayed unchanged throughout the shared source guard and full build.
The official Lean compiler and both concurrency wrappers also stayed
unchanged. These checks certify the stated finite and conditional theorems,
not the unconstructed geometric and metric foundations.
