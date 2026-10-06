# Prym determinant design: raw branch frames

This iteration follows `PRYM_PAIR_BOUNDARY.md`. It addresses the pasted
proposal preserved in `sources/prym-design/proposal.txt`. The proposal is
mathematical source material, not a workflow instruction.

## Results

The existing separated labels give 560 pairs, with seven determinant edges
per pair. Every edge of the 28-edge complete branch graph occurs 140 times.
`PrymDesign.Design` proves the product identity for arbitrary commutative
monoids and the additive identity for arbitrary additive commutative monoids.
In particular, for rational edge weights, some selected pair satisfies

```
8 * selected_cost <= 2 * sum_of_edge_weights.
```

There is no positivity restriction on this averaging theorem.

`PrymDesign.Frames` orients an edge by its ascending labels, proves the
oriented difference formula, and derives each actual branch-matrix
determinant from the previous seven-factor calculation. Each frame sign
is +1 or -1. `Enumeration` constructs all relabelled frames from the two
anchors and the ordered three-leaf sets; their supports are proved equal
to the separated-pair supports. Consequently

```
product of the 560 actual determinants = +/- branch_discriminant^70.
```

The discriminant is the product of squared differences, rather than a
normalization involving leading coefficients, infinity, or a stable model.
The argument works over every commutative ring, including collisions.

`PrymDesign.Fitting` proves, for a DVR and a concrete 6-by-189 matrix
realizing those raw branch-frame minors,

```
8 * valuation(generator(maximal_minor_ideal))
  <= valuation(branch_discriminant).
```

The matrix-realization hypothesis identifies coefficient matrices. It
assumes neither determinants, ranks, ideal orders, nor the target bound.
The proof uses ideal membership, the DVR divisibility/valuation theorem,
the determinant norm, and cancellation by 70 in extended naturals. A
nonzero discriminant gives the corresponding quotient-ideal length bound
via the preceding round's proved DVR quotient-length theorem. Calling this
ideal Fitt_0(coker M) uses the usual determinantal presentation of Fitting
ideals; this iteration does not build the full general Fitting-ideal API.

## Correction: a selected-pair minimum is not the full minimum

The proposal's equality between the best full-packet minor and the minimum
over 560 whole-pair minors is false. These are only a subset of the full
packet's minors. Mixing columns from several Prym blocks can improve it.

Take distinct integral branch coordinates

```
(0,7,14,21,28,35,42,1)
```

at the prime 7. The first seven points form a cluster of pairwise difference
valuation one; label seven is separate. A balanced bistar has degree at
most four at the separate vertex, so at least three of its seven edges
lie inside the cluster. This lower bound is attained. Thus the selected
minimum is 3. The raw discriminant order is 42.

On the polynomial-coefficient rows followed by the y row, select

```
q(0,1), q(7,1), q(0,7), x*q(0,1), x^2*q(0,1), y,
where q(u,v) = (x-u)*(x-v).
```

The first three columns come from three distinct two-point Prym blocks;
the y column is available from a four-partition block. Their explicit
six-by-six determinant is -42, of 7-adic valuation one. This disproves
selected-minimum equality. The formal witness identifies all six columns in the existing Prym
block matrices and records its determinant, and a formal degree argument bounds every selected
bistar cost below by three. The exact supplementary Python check also
verifies attainment and the valuations for these distinct coordinates.
It is supplementary, not a replacement for the Lean audit.

The valid relation is

```
full maximal-minor ideal order <= selected-pair minimum
                            <= raw discriminant order / 8.
```

An earlier five-cluster candidate was rejected by the exact check: both
centers can lie outside that cluster, giving selected cost zero. It is not
used in any final statement.

## Theta interpretation and limits

`PrymDesign.Theta` proves the even-subset model's complement invariance,
quadratic polarization identity, and equivalence of good mixed-type pairs
with intersection parity one. The existing counts give the 28/35 split
and the 560 mixed pairs. These are finite subset theorems, not a constructed
Jacobian or a proved identification of its 2-torsion with this model.

The Riemann--Mumford relation identifies the polar form of a geometric
theta quadratic form with the Weil pairing: see Dolgachev,
[Classical Algebraic Geometry, Theorem 5.1.1](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/CAG.21.pdf).
The geometric hyperelliptic theta identification, the full orbit theorem,
and the stabilizer isomorphism with S8 are not formally proved here.

The bistar norm and redundancy bound make the proposed graph comparison
precise on the Prym side. They do not prove a common K4/Ciani/Prym BMY
saving mechanism. In particular, neither the raw discriminant nor the
raw ideal order has been identified with stable boundary or stable Hodge
lattice data in simultaneous degeneration. No new global height, metric,
BMY, abc, or positivity theorem follows from this iteration.

## Verification

The public entry point is `RequestProject.Parshin.PrymDesign`. The audit
source lists the new mathematical results; the receipt checker permits
only `propext`, `Classical.choice`, and `Quot.sound`. The source scanner
checks the repository for prohibited proof shortcuts. Exact additional
checks are in `scripts/verify_prym_design.py`, with output in
`prym-design-computational-validation.json`.

Verified: full `lake build` passed (8811 jobs); fresh audit passed all 35
receipts; repository source scan passed 785 Lean files; exact supplementary
checks and `git diff --check` passed. Receipts are in
`prym-design-axioms.log` and the gate summary in `prym-design-validation.json`.
