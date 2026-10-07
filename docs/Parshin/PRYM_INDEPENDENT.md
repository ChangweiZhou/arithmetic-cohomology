# Independent attack on the stable Plücker gaps

Public entry: `RequestProject.Parshin.PrymIndependent`.
Namespace: `ArithCoh.Parshin.PrymIndependent`.

This development starts from the audited polynomial-packet commit
`54f341f800c5edbfcd1ec2038bd541b50cefd038`. It independently addresses the
logical gaps between polynomial packet algebra, actual integral frames,
Hermitian metrics, and a proposed tropical reduction. The additions occupy
their own modules; the concurrent `PrymTriple` development is separate.

## General frames and weighted minima

`GeneralFrames` proves the full rectangular source transformation law over
every commutative ring. From `T * stable = raw * U` it derives

\[
\det(T)\det(M_{\mathrm{st},B})
=\sum_C\det(M_{\mathrm{raw},C})\det(U_{C,B}).
\]

Thus a general source change mixes Plücker coordinates. Valuations of the
individual summands cannot replace valuation of the sum without additional
cancellation control. The module also proves inclusion of determinant ideals
under arbitrary source composition, equality for a rectangular source map
with a right inverse, and invariance under integral invertible source and
target changes. These are statements over the coefficient ring itself;
fraction-field invertibility alone is not integral invariance.

When `U = V * diag(c)`, the exact weighted minimum applies to the adapted raw
presentation `raw * V`. It does not silently reuse the original raw minors.
The DVR version retains infinite orders and the target cost by addition.
`FractionalFrames` supplies the corresponding valued-field framework, where
source weights may be negative. Neither module constructs the actual Hodge
lattices or their transition matrices. A finite cokernel-length interpretation
requires an integral stable matrix of generic full row rank; extracting its
order from a frame formula also requires a genuine nonsingular target frame.

## A metric must move with its coordinates

`HermitianPresentation` proves unitary invariance of the usual Gram matrix,
minor mass, and logarithmic envelope. More generally, for a supplied source
cometric `K` (the inverse source Hermitian metric), it proves

\[
(AP)(QKQ^*)(AP)^*=AKA^*,\qquad PQ=I.
\]

Hermitian symmetry, positivity, determinant positivity, and logarithmic
covariance are separate certified statements with their actual hypotheses.
Full row rank and positive metrics are required for interpretation as a genuine
norm. Totalized logarithms at zero are not treated as geometric norm values.

`MetrizedFrames` includes target coordinates. With target metric `H`, the
coordinate scalar for the squared exterior norm is

\[
\operatorname{Re}\bigl(\det H\cdot\det(AKA^*)\bigr).
\]

Under target basis change `P`, coordinates become `Q A`, `Q=P^{-1}`, while
the target metric becomes `P^* H P`. The scalar is unchanged. This is distinct
from the quotient metric matrix `(AKA*)^{-1}`, whose target-frame covariance
is `P* (AKA*)^{-1} P`. The module formalizes that covariance as well.

`WeightedGram` proves the diagonal-cometric Cauchy–Binet expression

\[
\det(A\operatorname{diag}(w)A^*)
=\sum_B |\det A_B|^2\prod_{j\in B}w_j,
\]

with the complex/real casts made explicit. Positive weights and a nonzero
selected minor imply positive mass. The weights are specified metric data;
they are not inferred from a branch cluster picture.

The normalization matters even for symmetric squares. Products `u²,uv,v²`
of an orthonormal Hodge basis generally are not an orthonormal symmetric-square
basis. The precise normalization depends on the chosen symmetric-tensor
convention and must be reflected in the supplied cometric.

The integer matrices `[1]` and `[1,1]` give a completely formal counterexample:
they have the same integral image and maximal-minor ideal, but their complex
minor masses under their separately standard source metrics are `1` and `2`.
Their logarithmic costs differ strictly. This proves that finite image data
alone does not choose an archimedean norm. It does not refute a fixed canonical
packet, or compression with its correctly transported quotient metric.

## A positive nonhyperelliptic algebraic route

`Quadrics` constructs the actual coefficient matrix of the six products

\[
xy,\ xz,\ yz,\ xw,\ yw,\ zw,\qquad w=ax+by+cz.
\]

Its determinant is `a*b*c`. Over every commutative ring, these products span
all six quadratic coordinates when `a,b,c` are units. The geometric transport
theorem assumes actual specified source products and their per-column target
coordinates. It does not assume rank or surjectivity.

There is an independent paper deduction for smooth nonhyperelliptic genus-three
curves over an algebraically closed characteristic-zero field. It uses these
standard geometric inputs, which are not constructed in this module:

1. The canonical curve is a smooth plane quartic with 28 bitangents, each
   corresponding to a distinct effective odd theta characteristic `theta_i`.
2. A bitangent `l_i` has contact divisor `2 D_i`, with `O(D_i)=theta_i` and
   `theta_i²=K`. For distinct theta characteristics, the square of the section
   with divisor `D_i+D_j` lies in the full Prym packet and is a nonzero scalar
   multiple of `l_i*l_j`.
3. The dual quartic is irreducible of degree 12, and every bitangent point on
   it has multiplicity at least two. Bézout bounds the bitangent points on any
   dual line by six.
4. Restriction identifies the six plane quadrics with `H⁰(2K)`.

Choose three independent bitangent forms. Their three coordinate lines in the
dual plane contain at most 18 of the 28 bitangent points, so a fourth lies on
none of them. Its three coefficients are nonzero. The certified determinant
criterion then proves that the full smooth Prym packet is surjective.
This argument addresses smooth rank, including hyperflex cases. It supplies
no integral stable boundary bound or arithmetic metric comparison.

The bitangent/theta facts and the dual-degree argument are discussed in
[Lehavi, sections 1.1, 1.13, and 6.5](https://arxiv.org/pdf/math/0111017v2).

## What cluster distances do not determine

`Cancellation` constructs, for every positive integer `n`, the eight integral
roots

\[
(0,1,2,-1+11^n,3,4,5,6).
\]

They have distinct residues modulo 11, and every off-diagonal difference has
11-adic order zero. An explicitly constructed polynomial `2x2` matrix has
determinant `-11^n`, hence order `n`. The module proves that no function of
the branch-distance order data alone recovers that determinant order on this
family. Its matrix is explicitly not the Prym packet. This refutes the general
inference from linear cluster depths to determined valuations of arbitrary
polynomial minors. It does not refute a special theorem for the full packet's
optimized minimum, which may eliminate cancellation by redundancy.

## Exact graph optimization and linear comparison bounds

`ParallelEnergy` constructs an actual unit-charge Poisson solution for a
two-vertex graph with a nonempty finite set of positive parallel-edge lengths.
It proves an attained minimum and an exact excess-energy identity:

\[
R=\left(\sum_e\ell_e^{-1}\right)^{-1},\qquad
f_{\min,e}=R/\ell_e,
\]
\[
\sum_e\ell_e f_e^2
=R+\sum_e\ell_e(f_e-f_{\min,e})^2
\quad\text{when }\sum_e f_e=1.
\]

The Poisson solution is constructed, rather than supplied as a hypothesis.
For four edges, the resistance is proved to equal

\[
R=\frac{abcd}{abc+abd+acd+bcd}.
\]

`Tropical` studies the explicit four-banana epsilon table expression

\[
E(a,b,c,d)=\frac{2(a+b+c+d)}9+\frac49R.
\]

For the slice `F(x)=E(x,1,1,1)`, it proves the exact strict midpoint gap

\[
F\left(\frac{a+c}{2}\right)-\frac{F(a)+F(c)}2
=\frac{(a-c)^2}{3(3a+1)(3c+1)(3(a+c)/2+1)}.
\]

Consequently no affine formula holds on any nonempty positive open interval.
This excludes a finite subdivision into affine intervals as a mathematical
corollary; no general Lean definition of piecewise linearity is claimed here.

The same module proves a useful replacement for the incorrect exact polyhedral
reduction, for all four strictly positive lengths:

\[
0<R\le\frac{a+b+c+d}{16},\qquad
\frac{2(a+b+c+d)}9<E\le\frac{a+b+c+d}{4}.
\]

The resistance bound is certified by an explicit sum of six nonnegative
weighted squares. These linear bounds can be used in the appropriate direction
in a comparison inequality, while exact comparison remains rational.

The identification of `E` with Zhang's actual graph invariant is the external
table theorem in [Cinkir, Table 8, type II](https://arxiv.org/pdf/1405.7413).
The graph resistance and its minimum-energy characterization are proved here;
the general Zhang invariant is not constructed.

## Remaining geometric obligations

The proved modules separate these obligations rather than assume them resolved:

- Construct the stable target `H⁰(omega²)` lattice and the actual source
  anti-invariant Hodge lattices on admissible double covers, with characteristic,
  ramification, base-change, and integral Prym comparison hypotheses stated.
- Identify the real multiplication map in those frames, including non-diagonal
  polynomial basis changes and any fractional scaling factors.
- Construct the actual symmetric-square Hodge metrics and prove that the
  supplied cometrics and target metrics represent them.
- Prove descent and stable extension of the proposed full-packet object.
- Establish a special no-cancellation or enhanced residue-data theorem before
  claiming that the optimized stable defect depends only on a cluster cone.
- Prove a relation between the resulting arithmetic degree and the precise
  Hodge/boundary/archimedean terms in a specified target height inequality.

The references on integral hyperelliptic differentials are useful inputs, with
their hypotheses: [Kunzweiler](https://link.springer.com/article/10.1007/s40993-020-00200-6)
and [Muselli](https://doi.org/10.1017/s001708952400003x). They do not by themselves
supply the bicanonical target and integral compatibility of every Prym product.

## Verification

`PrymIndependent/Audit.lean` lists every theorem and non-abbreviated definition
in this development. Fresh kernel receipts, source hashes, source scanning,
build status, and whitespace checks are recorded separately in
`prym-independent-validation.json` and `prym-independent-axioms.log`.
The allowed axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
The targeted entry-point build and all 119 fresh dependency receipts passed.
The optional full-repository build was interrupted while compiling the separate,
concurrent `PrymTriple.Labels` development, after the independent audit module
had also built. This record does not claim a successful full-repository build.
The nine proof modules contain 93 theorems and 26 definitions. Reproduce the
checks from the repository root with:

```sh
lake build RequestProject.Parshin.PrymIndependent
lake env lean RequestProject/Parshin/PrymIndependent/Audit.lean > docs/Parshin/prym-independent-axioms.log
python3 scripts/check_axioms.py RequestProject/Parshin/PrymIndependent/Audit.lean docs/Parshin/prym-independent-axioms.log
python3 scripts/check_source.py
lake build
```

The audit file deliberately uses an ordinary import: Lean 4.28 prohibits
`#print axioms` inside a file with the new `module` header. Proof modules retain
that header.

No arbitrary stable-boundary theorem, geometric Hodge metric, global height
inequality, BMY result, or ABC result is asserted by this development.
