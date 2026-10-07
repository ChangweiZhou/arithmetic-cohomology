# The normalized Prym torsion bottleneck

This iteration narrows the analytic comparison needed by the full genus-three
packet. It derives the exact 63-root RR ledger, identifies the useful direction
of the remainder estimate, and reduces the twisted spectral term to a normalized
partition ratio or a four-point insertion ledger. It does not prove the global
kernel-degree inequality.

The Lean namespace is `ArithCoh.Parshin.PrymTorsionBudget`. Standard geometric
and analytic inputs remain explicit hypotheses. No new axioms are installed.

## The exact arithmetic ledger

Write `q_eta`, `q_2` for Quillen determinant degrees and
`tau_L = log(norm_L2 / norm_Q)` for unsquared determinant norms. In the
Dolbeault convention used below, `tau_L = (1/2) log Det* Box_L`.
The individual RR inputs are

    12 q_eta = W + D + 6 V_eta + kappa d + epsilon_eta,
    12 q_2   = 13 W + D + kappa d + epsilon_2.

Here `D` is the finite discriminant degree. It is distinct from the normalized
scalar spectral determinant `D_Ar` below. The vertical quantity is
`V_eta = omega·eta + eta²`; generic two-torsion does not by itself set it to zero.

For 63 nontrivial roots,

    rho = -tau_2 + (2/21) sum_eta tau_eta,
    B   = q_2 - (2/21) sum_eta q_eta - d log 2 + rho,
    R   = -(4/7) sum_eta V_eta - 5 kappa d - 12 d log 2 + 12 rho,
    12 B = 7 W - 5 D + R + epsilon_2 - (2/21) sum_eta epsilon_eta.

The `log 2` term comes from the symmetric quotient metric, rather than an
orthonormal identification of a symmetric square with three arbitrary copies.
`FullPacket.lean` also derives the direct-image ledger from the individual
metric identities and retains finite `H^1` torsion and source/target lattice or
metric discrepancies. It proves actual averaging over all 3906 distinct ordered
pairs; equivalently the average over 1953 unordered pairs gives the same budget.
Nonnegativity of the individual finite torsion degrees does not control their
normalized difference from below; that difference still needs its own estimate.

The crucial sign is

    W <= 3 D + H  iff  B - R/12 <= (4/3) D + (7/12) H.

An independently proved upper bound for `B` needs a **lower** bound for `R` to
give an upper bound for `W`. Conversely, a bound for `W` gives an upper bound for
`B` only with an **upper** bound for `R`. `OneSided.lean` proves both directions
and the consumers with RR, cohomological, and extension corrections retained.

## Which existing torsion formula actually applies

[Wentworth's equation (1.3)](https://arxiv.org/pdf/1008.2914) is stated for
nonspecial admissibly metrized line bundles. The integrated identity follows by
clearing the evaluation determinant and applying Andreief's identity. Its
application only needs nonspeciality, rather than the stronger degree cutoff in
the supplied draft's integrated proposition.

For a smooth genus-three curve and a nontrivial two-torsion root `eta`, Serre
duality gives `H^1(omega eta) = H^0(eta^-1) = 0`; its section rank is two.
`omega²` has degree eight, no `H^1`, and section rank six. Base points do not
invalidate the integration: generic evaluation tuples exist for an independent
section basis, and the cleared identity extends across the exceptional locus.
These geometric statements and the integration theorem have not been
constructed in this Lean package.

Use residual Arakelov area and the induced admissible line metric, as in
Wentworth's section inner product. Put

    P = log det Im Omega,
    D_Ar = log(Det* Delta_Ar / Area_Ar),
    T_L = Det* (2 dbar_L^* dbar_L),
    T_L = (B_3,deg L / m!) exp(-D_Ar/2 + P/2) Z_L.

In this formula `Z_L` integrates the product of Green factors and squared theta
norm over `m` points. The exact theta convention matters:
[Wentworth, equation (2.6)](https://www.math.umd.edu/~raw/papers/arakelov.pdf)
uses the Gaussian, lattice-periodic theta norm without `det Im Omega` to the
one-half power in its squared norm. A modular Petersson squared theta norm
includes that factor. The supplied draft's word "invariant" is ambiguous here.

Keep the period factor explicitly by defining

    Ztilde_L = exp(P/2) Z_L,
    Q = (product_eta Ztilde_(omega eta))^(2/21) / Ztilde_(omega²).

Equivalently, `Q = exp(5P/2) (product_eta Z_eta)^(2/21) / Z_2`.
With `b_4 = log(B_3,4/2!)` and `b_8 = log(B_3,8/6!)`,

    rho = C_3 - (5/4) D_Ar + (1/2) log Q,
    C_3 = (6 b_4 - b_8)/2.

The common scalar anomaly does **not** cancel: the total source coefficient is
six and the target coefficient is one. Using `delta = c_3 - 6 D_Ar`, its
remaining delta coefficient is `5/24`. The factorial constants are retained:

    b_4 =  2 log(2 pi) + c_3/4 - log 2,
    b_8 = -2 log(2 pi) + c_3/4 - log 720.

`Bosonization.lean` proves these numerical consequences from each individual
integrated identity, including positivity, the product/log conversion, and
uniqueness of the normalized ratio from the spectral data. It does not define
theta functions or the geometric partition integrals.

These formulas are initially single-complex-fiber identities. For global
arithmetic degrees, sum the spectral logs and scalar determinants over the
archimedean index set and multiply the positive partition functions. The
universal `b_4,b_8` constants receive the same embedding multiplicity. The
`Archimedean.lean` adapter proves these actual finite-sum/product conversions;
real/complex weights must match the eventual arithmetic-degree convention.

Normalizing residual area to probability scales the two-point `Z_eta` by
`Area_Ar^-2` and the six-point `Z_2` by `Area_Ar^-6`. Consequently
`Q_probability = Area_Ar^-6 Q_area`, and the spectral formula using
`Q_probability` needs the additional term `3 log Area_Ar`. The mass converters
in `Bosonization.lean` retain it. Changing to canonical probability volume is a
different, generally pointwise measure comparison.

## A concrete one-sided target

A normalized scalar upper wall `D_Ar <= U_3` and `Q >= exp(-A)` give

    rho >= C_3 - (5/4) U_3 - A/2.

Together with an upper bound for the vertical sum, this gives a lower bound for
the RR remainder. This is the direction needed to convert an independently
established budget upper bound into the desired bound for `W`.

A uniform positive lower wall for `Q` is sufficient, but stronger than necessary.
The exact condition for `rho >= L` is

    Q >= exp(2(L - C_3) + (5/2) D_Ar).

This permits boundary-renormalized estimates. A raw scalar determinant upper
wall alone cannot replace a normalized `D_Ar` wall without an appropriate area
estimate. The delta lower wall directly gives the latter.

The analytic comparison is a **relative geometric-mean** estimate:

    (geometric_mean_63 Ztilde_(omega eta))^6 >= c Ztilde_(omega²).

One good detector, positivity, or a lower bound for the sum of the partition
functions does not establish this estimate. Jensen gives an upper bound for an
average of logarithms from an arithmetic mean, which runs in the opposite
direction. The Lean numerical countermodel for mere positive partition data is
not a degeneration of curves and is not a geometric counterexample.

On a fixed thick part, the nontrivial roots lie on a finite cover of a compact
moduli region and the cohomology dimensions stay constant. Smooth dependence
of primed determinants therefore gives two-sided bounds for `rho` there. The
new global analytic work is uniform boundary comparison; the compactness
argument is a standard paper-level input, rather than a Lean construction of
the moduli cover in this package.

## Four point insertions give another exact test

Choose a nonzero section `s_eta` of `omega eta` and list its four zeros with
multiplicity. Tensoring successively by their point divisors gives

    omega eta -> ... -> (omega eta)(div s_eta) = omega².

The last equality uses `eta² = 1`. Every insertion is nonspecial: the initial
bundle has no `H^1`, and the subsequent dual bundles have negative degree.
Repeated zeros cause no difficulty for successive applications of
[Wentworth's insertion theorem](https://arxiv.org/pdf/1008.2914).

For each root define the four-step sum

    S_eta = sum_j (log det Toeplitz_eta,j - log Bergman_eta,j - log(2 pi)).

The insertion identities give `log T_2 - log T_eta = S_eta`, hence

    rho = (5/2) log T_2 - (1/21) sum_eta S_eta.

An upper bound for the insertion sum and a lower bound for `log T_2` have the
useful direction. `InsertionChain.lean` proves the actual indexed telescoping
and these conditional consumers. The section/divisor construction, Toeplitz
compressions, Bergman densities, and their estimates remain geometric producers.
Constant rescaling of the final admissible bundle metric leaves the spectral
determinant unchanged; surface-metric changes require their own anomaly formula.
Changing the operator from Wentworth's `2 dbar^* dbar` to `dbar^* dbar` shifts
`rho` by `+(2/3) log 2`; the separate converter retains the input spectral
scaling identities from [Wentworth's Addendum](https://www.math.umd.edu/~raw/papers/CAG-Addendum.pdf).

## What Ricci flow does and does not supply here

The supplied Ricci-flow note organizes the scalar anomaly within a fixed
conformal class. An already admissible line metric is stationary under its
bundle-metric flow. This does not estimate `Q` as the curve varies in moduli.

The note's `prop:nogo-invariance` does not justify retaining the same twisted
divergence after replacing the residual surface metric by a Ricci-flow metric:
the bosonization identity used there is for the residual metric, and the other
metric-anomaly terms cannot be held fixed. Even an error of order
`log |t|^-1` could cancel the proposed leading term. The degree `g-1` obstruction
therefore supplies no counterexample to our degree-four/eight comparison.

[Yoshikawa's degeneration theorem](https://arxiv.org/html/2602.14797v2)
provides expansions for twisted canonical bundles with an extending Nakano
semipositive Hermitian bundle and an ambient Kähler metric. Applying it here
requires checking extension and positivity of the actual roots and comparing
that metric with the singular residual Arakelov metric. Its expansion is not
already the needed global one-sided kernel inequality.

The other chat's `PrymArakelovSeparating` package addresses the prescribed
residual target metric on a separating degeneration. That local calculation and
this RR/torsion reduction are complementary. Actual global determinant/RR
realization, boundary comparison producers, and the independent upper bound for
the global Hodge/kernel budget remain open.

## Validation

The package has five proof modules with **54 theorems and 12 definitions**.
The audit requests all 66 authored declarations. Standard analytic input
identities and the new partition/insertion inequalities are not proved by those
receipts; the receipts certify the stated Lean deductions.

Fresh package and full-repository build results, exhaustive authored-declaration
axiom receipts, and source hashes are recorded in
`PRYM_TORSION_BUDGET.validation.json`. Full Lake build passed 9012 jobs; the
combined integration build passed 3642. Fresh audits passed all 66 declarations
here, all 126 in `PrymArakelovSeparating`, and all 74 in the existing
`PrymSeparating` compatibility package. The whole-project source scan passed
986 files. This package has no linter warnings; three nonsemantic warnings in
the companion package are recorded in its validation.
