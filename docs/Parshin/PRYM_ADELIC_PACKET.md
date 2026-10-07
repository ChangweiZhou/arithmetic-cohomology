# The global Prym determinant packet and its section estimate

The direct determinant line is a useful replacement for the rank 183 kernel
as the main interface. Its tensor construction and arithmetic degree can be
formalized without a general vector bundle RR consumer. The proposed upper
bound still requires a common rational section with controlled finite divisor
and metric. Bounds in independently chosen local detector frames do not give
that control through the product formula alone.

The new package is `RequestProject.Parshin.PrymAdelicPacket`, in namespace
`ArithCoh.Parshin.PrymAdelicPacket`. It constructs actual tensor modules and
metrized fractional ideals. Geometric root extensions, identification with
cohomological determinants, specialized arithmetic RR, and the final global
inequality remain separate inputs.

## The actual packet line

`AlgebraicLine.lean` constructs the heterogeneous tensor module

    H63 = lambda_2^63 tensor product_eta (dual lambda_eta)^6.

For genuine invertible modules it proves invertibility from the canonical dual
evaluation, rather than declaring a Picard class. It supplies finite
projectivity, local free rank one, actual isomorphisms for changes of the input
line models and root labels, and the Picard class computed from the tensor
module. The dual exponent is also parameterized; six gives the genus three
packet. This construction accepts actual input lines but does not construct
the geometric roots or determinant functor.

`FractionalPacket.lean` constructs the analogous actual metrized fractional
ideal over a number field. Its degree is derived from multiplicativity of ideal
norms and the weighted metric sum:

    deg H63 = 63 deg lambda_2 - 6 sum_eta deg lambda_eta.

The symmetric quotient convention changes the log metric by `63 log 2` at each
infinite place. Thus the corresponding normalized degree is

    deg H63_sym / 63
      = deg lambda_2 - (2/21) sum_eta deg lambda_eta - d log 2,
    d = sum_w mult(w) = [K:Q].

This identifies the tensor combination, its metric normalization and its degree
as three distinct pieces of the adapter.

## The common section requirement

For an actual metrized fractional line `L` and one nonzero element `c` of the
number field, the existing proved number field product formula gives

    deg L = finiteSectionDegree(L,c) - infiniteSectionLogNorm(L,c).

If `e_w` is instead a separately selected frame at each infinite place,
`SectionAssembly.lean` proves

    deg L = finiteSectionDegree(L,c)
            - sum_w mult(w) log ||e_w||
            - sum_w mult(w) log |c/e_w|_w.

The last sum is the transition cost. It cancels when every `e_w=c`; independent
local minimization does not make it vanish. The exact upper bound consumer
retains this cost and the finite contribution of the common section.

A concrete arithmetic line family over Q proves that this distinction matters.
Take the unit lattice with log norm of its generic basis
`-1/2 log(1+n^2)`, and use local frame `n`, for positive integers `n`. Then

    finiteSectionDegree(L_n,1) = 0,
    -1/2 log 2 <= log ||n|| <= 0,
    transition(1,n) = -log n,
    deg L_n = 1/2 log(1+n^2) -> infinity.

These statements, including unboundedness, are Lean theorems about actual
fractional ideals and metrics. They disprove the abstract inference from
bounded local frame norms and zero finite cost to a degree bound. They are not
curves or counterexamples to the Prym conjecture. Choosing `n` as the common
section transfers `log n` into its finite cost, also by a checked theorem.
Compactness can bound a metric
in a local trivialization; it does not by itself bound the height of the
nontrivial line or its transition data.

## A Petri section gives a concrete global candidate

The genus three Petri line is
`P = det f_*omega^2 tensor (det f_*omega)^(-4)`. On smooth curves its class is
`9 lambda`, whereas the packet class is `441 lambda = 49 (9 lambda)`.
The elementary class matching is checked, including a twelfth power version
that retains possible class group torsion.

For nonhyperelliptic generic fibers, the Petri determinant supplies a nonzero
section. Its order is the Horikawa index. On stable genus three traits the
relations are `ord chi'_18 = 2 Ind + 2 delta` and
`Ind = mult(H_hyp) + 2 delta_1`. Smooth hyperelliptic special fibers therefore
introduce interior orders even when there are no nodes.
These geometric identities are standard inputs from
[de Jong, Propositions 9.1 through 9.6](https://arxiv.org/pdf/1711.02990), rather
than new geometric constructions in this package.

`PetriLedger.lean` constructs the actual arithmetic comparison line

    Q_m = H63^m tensor dual(P^(49m)).

Its degree gives a lossless common section decomposition

    m deg H63 = 49m interiorSectionCost + remainingCost,

where `remainingCost` retains the chosen boundary term, the norm of that same
Petri section and `deg Q_m`. The interior cost is defined as the residual finite
section contribution. Identifying it with a geometric hyperelliptic divisor
still requires an adapter. The checked inequality equivalence shows exactly
how much upper control is needed on that term. Nonnegativity gives a lower
bound, so it cannot justify dropping the term from an upper bound.

## Boundary root extensions need a corrected interface

A square trivial generic root need not extend as a square trivial line on the
original nodal scheme. Tame twisted curves and quasi-stable models accommodate
roots that do not have that scheme level description. Even a finite Neron
model of torsion does not automatically represent torsion line bundles on a
semistable scheme. See [Chiodo on twisted roots](https://arxiv.org/abs/math/0603687)
and [Chiodo on torsion Neron models](https://arxiv.org/abs/math/0603689).

`RootObstruction.lean` proves the underlying local parity obstruction in an
actual DVR and its fraction field: an odd uniformizer power cannot be a unit
times a square. It also constructs the actual sign action and its tensor
square. In characteristic different from two the tensor square is trivial,
but the sign line has no equivariant trivialization. Killing a determinant
character does not make the individual coefficient line descend. Ordinary sign
operators in characteristic two are treated separately from nonreduced mu2
representations.

A scheme based adapter can instead extend a generic root by a line `L_eta`
with `L_eta^2 = O(V_eta)` for an explicit vertical divisor. Its correction must
enter RR. Another route retains square triviality on a twisted curve and
requires a determinant producer for that stack. Neither global producer is
constructed here, and the dyadic case remains a separate task.

`BoundaryClass.lean` keeps a published codimension one correction explicit.
On the characteristic zero partial compactification containing smooth and irreducible one-node
curves, the standard class inputs are

    4 q_eta = 4 lambda - r_eta,   target = 13 lambda - delta.

They imply

    4 H63 = 1764 lambda - 252 delta + 6 sum_eta r_eta,
    4 (H63 - 49 Petri) = -56 delta + 6 sum_eta r_eta.

The root correction comes from [Farkas and Ludwig, Propositions 1.6 and 1.7](https://ems.press/content/serial-article-files/31723?nt=1).
In the tame irreducible one-node case the existing census has 31 fixed
nonzero labels and 16 moving pairs. With the geometric divisor pullbacks on
the common cover `t=s^2` supplied, the 32 moved labels give
`sum r_eta = 16 delta_0`. Thus `4 H63 = 1764 lambda - 156 delta_0` and
`4 (H63-49 Petri) = 40 delta_0`.
These are class identities under the stated inputs. They do not assert an
arithmetic degree, a metric comparison, or an all-strata extension.

They suggest a precise one-node arithmetic test. For actual lines set
`X = deg Q_1 - 10 D_0`, retaining every discrepancy in `X`. The proved Petri
degree ledger says that `deg H63 <= 84 D_0 + F` is equivalent to

    49 finiteSectionDegree(P,s) - 49 infiniteSectionLogNorm(P,s) + X
      <= 74 D_0 + F.

The class computation does not bound `X`. This combined section estimate,
rather than bounds on unrelated frames, is the remaining arithmetic target.

## The RR consumer retains the remainder

`RRBridge.lean` starts from actual metrized fractional lines and constructs
metric changes without altering their lattices. It identifies the resulting
packet degree with the existing full packet torsion ledger. Supplying each
individual standard RR identity gives

    12 B = 7 W - 5 D + R,
    B = deg H63_sym / 63,

with vertical terms, metric changes and individual RR errors retained. It does
not prove those RR identities or identify the arbitrary metrics with geometric
Hodge or Quillen metrics.

Comparison with direct image H0 determinants still requires the finite H1
torsion and integral extension corrections retained by the previous
`PrymTorsionBudget.FullPacket` consumer.

The proposed upper estimate alone does not imply BMY. The checked consumer is

    deg H63_sym <= 84 D + 63 H,   R >= r
      implies W <= 3 D + (12 H-r)/7.

Equivalently, the quantity to bound is `B-R/12`. The lower remainder estimate
from the normalized torsion and vertical comparison remains necessary.

## The S6 endpoint and the next geometric work

Sparkie's published S6 endpoint has actual `arithmeticLambdaLine` and canonical
`SERRE_lambda`, with integral model and cover coherence and the P1 normalization
at a fixed chosen embedding. Its
[final scope report](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e1af08190c8834e0d0b8c28a7532f9c060ae628b/docs/S6_FINAL_SERRE_NORMALIZATION_2026-10-05.md)
excludes embedding independence, metric realization and arithmetic RR. The
stronger S6 source is on that separate published commit; this checkout has not
merged it. The new packet has a generic actual line interface, not an already
instantiated S6 cohomology consumer.

The useful next target is an actual comparison with a powered Petri line,
retaining boundary, vertical, integral and metric discrepancies. This would
supply a common section and expose its interior divisor. Then the mathematical
estimate must bound the resulting combined interior and archimedean cost,
while the specialized RR bridge supplies a lower remainder bound. The
rank 183 kernel can remain a diagnostic object without serving as the main
input to a general vector bundle RR theorem.

## Verification

Lean 4.28.0 full `lake build` passed with 9021 jobs. The combined packet and
audit build passed with 3495 jobs. The package has seven proof modules,
71 theorems, 29 definitions and five named instances. A separate fresh Lean
run returned all 105 requested axiom receipts, each using only `propext`,
`Classical.choice` and `Quot.sound` where needed. The whole project source scan
passed across 995 Lean files. The new package has no compiler or linter warnings;
older dependency warnings are present in the repository build log.

[The validation manifest](PRYM_ADELIC_PACKET.validation.json) binds these checks
to source and log hashes. [The remote interface record](PRYM_ADELIC_PACKET.remote-interface.json)
records the separately published S6 source hashes and its integration scope.
