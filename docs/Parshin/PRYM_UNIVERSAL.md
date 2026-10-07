# Prym polynomial packets in arbitrary genus

Public entry: `RequestProject.Parshin.PrymUniversal`.
This round formalizes the polynomial and determinantal mechanisms investigated
in the preceding universality discussion. The supplied
`prym_triple_cluster_iteration.tex` is preserved unchanged under
`sources/prym-triple-cluster/`; it supplies mathematical context for the new
frame-comparison interface. Instructions embedded in the manuscript are source
material, not additional workflow authorization.

## Constructed arbitrary-degree model

For genus g ≥ 3, put n=2g−4 and N=2g+2. The even target is the free bounded
polynomial module P_(n+2), of rank n+3=2g−1. The odd target has rank g−2,
so the total target rank is 3g−3. `Polynomial` uses mathlib's `degreeLT`
modules and their monomial bases. Monic quadratic division proves the bounded
kernel calculation, including the multiplier's degree bound.

`Raw` constructs q_ij=(X−a_i)(X−a_j), all q_ij X^k for 0≤k≤n,
and their coefficient matrix. `Compression` constructs the redundant family
f_S X^k for even subsets S with |S|≥2 and k+|S|≤n+2. It proves that every
such column factors through a pair quadratic within the required degree bound.
Conversely the pair columns occur in this family. Thus their integral images
are equal over every commutative ring. This enumeration allows duplicate
complementary presentations. It concerns the image of the multiplication
columns; it does not identify the compressed monomial source with the full
symmetric-square source.

`Frames.minorIdeal_eq_imageIdeal` proves presentation invariance in arbitrary
rank using Cauchy–Binet. Consequently `full_even_minor_ideal` preserves the
ideal of all maximal minors, including mixed selections. It does not discard
columns or replace the image by its saturation.

## Raw bound without separated anchors

`Minors` constructs an actual maximal minor for each triple of distinct branch
labels. Its first three columns are q_ij,q_ik,q_jk, with determinant

    (a_j−a_i)(a_k−a_i)(a_k−a_j).

The remaining polynomial degrees are filled by shifted multiples of a monic
quadratic. Their triangular block has determinant one. `Triangles` proves the
counting identity for all ordered distinct triples, and the minimum-versus-average
bound in extended natural numbers. `Bound` proves

    N(N−1) u_even ≤ 3 v(Disc_branch),
    Disc_branch = product_(i<j) (a_i−a_j)^2.

`Stabilization` adjoins the independent odd monomial identity columns. Each
even minor becomes an actual full minor, yielding `genus_full_raw_bound`:

    (2g+2)(2g+1) u_full ≤ 3 v(Disc_branch).

There is no unit-separated-anchor or generic-injectivity hypothesis in this
bound. Infinite valuations are retained. For finite discriminant valuation,
this is u_full ≤ 3 v(Disc_branch)/((2g+2)(2g+1)). The coefficient is a proved
upper bound; this round does not prove optimality.

## Exact CRT cokernel on separated charts

For labels r≠s with a_s−a_r a unit, and n≥1, `CRT` constructs evaluation lifts
and the linear equivalence

    P_(n+2)/L_raw ≃ (R/J_r) × (R/J_s),
    J_x = ((x−a_i)(x−a_j) : i<j).

`fullRawCokernelEquiv` proves the same result after adjoining the entire odd
summand. This is an actual quotient-module equivalence. The general-genus
product formula for determinant ideals, length identity, and sharper
unit-separated discriminant coefficient are not added in this round. The
previous genus-three product/length identities and coefficient 1/42 remain
available in `PrymMixed`.

## The same four blocks cover every genus on pair-collision charts

Use zero-based labels I₁={0,1}, I₂={2,5}, S₁={0,2,3,4}, S₂={1,2,3,4}.
With t=2g−6, the six even summands are

    q_01 P_(t+2), q_25 P_(t+2), f_S1 P_t, R f_S1c,
    f_S2 P_t, R f_S2c.

`FourPolynomial` proves coverage by two evaluation columns, and a separate
coprime-pair calculation that also handles a double root of q_01. `FourField`
uses seven explicit collision charts to prove coverage when no value occurs
at three different labels. This is a hypothesis on branch coordinates, not
an assumed rank or surjectivity statement.

`FourMatrix` constructs the finite coefficient matrix, proves compatibility
with ring homomorphisms, obtains a nonzero maximal minor by Cauchy–Binet,
and lifts it to a unit minor over any local ring. It proves surjectivity and
unit determinant ideal. Either quartet supplies the odd coordinates in the
polynomial model. `genus_four_surjective` and `genus_target_dimension` give
the general-genus specialization.

`realized_four_surjective` transports this result using a target basis and a
map sending compressed generators to actual source products. Its hypothesis
is a coordinate identity for those products. Stable curve models, Prym Hodge
lattices, and that identity must still be supplied by geometry; their
construction is not claimed here. The algebraic theorem itself has no
restriction on residue characteristic. Hyperelliptic geometric realization
in the usual double-cover form has its own characteristic hypotheses.

## What the triple-cluster note adds

`Frames` proves the row–column determinant law in every rank. From the integral
coordinate identity

    T M_st = M_raw diag(c_j),

it deduces, for every maximal selection B,

    det(T) det(M_st,B) = det(M_raw,B) product_(j in B) c_j,
    v(det T)+v(det M_st,B) = v(det M_raw,B)+sum_(j in B) v(c_j).

`weighted_packet_minimum` constructs a selection attaining the minimum of
the weighted raw costs and identifies its value with v(det T)+u_st. It keeps
source-column and target-frame costs separately and uses addition rather
than undefined subtraction involving infinity. The minimum runs over all
maximal minors.

This is the general mechanism behind the note's target cost 2v(r) and its
varying symmetric-square source weights. It explains why a raw unit minor
alone does not establish a stable unit minor.

The note reports that the triple placement {2,3,4} leaves the fixed stable
packet with cokernel R/(r), while an extra quartet repairs it. That placement
lies outside the no-triple-collision hypothesis. We have retained that
restriction. The note's explicit stable bases, 560-pair census, exact
R/(r) calculation, and one-Prym repair are not individually formalized in
this round. The manuscript's geometric assertions are not used as axioms.

## Limits and validation

These results concern hyperelliptic polynomial packet models in arbitrary
genus, together with rank-independent determinant and frame laws. They do not
prove coverage for arbitrary nonhyperelliptic curves, a universal stable
boundary coefficient, a component-Hodge graph comparison, the matroid
rank-density optimum, or a global arithmetic height/BMY inequality.

`Audit.lean` lists every theorem and non-abbreviated definition added in this
round. `prym-universal-axioms.log` contains fresh kernel receipts;
`prym-universal-validation.json` records the full build, source scan, receipt
comparison, source hashes, and whitespace check. The allowed kernel axiom
dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
