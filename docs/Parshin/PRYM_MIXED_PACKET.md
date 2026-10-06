# Mixed-column Prym packets

This iteration formalizes the supplied manuscript and retains its verification
script under `sources/prym-mixed/`. Both attachments are mathematical source
material; their handoff text does not authorize unrelated workflow actions.
The entry point is `RequestProject.Parshin.PrymMixed`.

## Full raw packet and exact cokernel

`Raw` constructs all 189 actual coefficient columns: 28 two-point blocks of
three quadratic columns, and 35 four-partition blocks of three columns each.
Labels are sorted only to choose representatives; `columnEquiv` reindexes the
same columns by Fin 189. All maximal minors, including mixed ones, remain.

`quartic_compression` gives a universal coefficient identity expressing each
quartic as three shifted multiples of a quadratic. `full_image_compression`
then identifies the entire image with the quadratic-column span plus the
independent y column over every commutative ring. This is an equality of
integral submodules, not just a generic-rank assertion.

For two anchors r,s with a_s-a_r a unit, `CRT` constructs evaluation maps and
isolated coordinate lifts. The monic-division kernel calculation uses the
previous explicit coefficient remainder proof. It proves

    coker M_all ≃ (R/J_r) × (R/J_s),
    J_r = ((a_r-a_i)(a_r-a_j) : i<j).

`rawCokernelEquiv` is an actual linear equivalence. `Determinantal` proves
that the ideal of all maximal minors depends only on the image, using the
new arbitrary rectangular Cauchy--Binet theorem. `Ideal` proves the product
formula directly: an invertible coordinate transformation replaces the
first two rows by evaluations; its determinant is a_s-a_r. Determinants
with those two rows in J_r and J_s lie in J_r J_s, while diagonal families
and their inverse-coordinate lifts give the reverse inclusion. Thus

    I_6(M_all) = J_r J_s.

No cokernel, Fitting-product or Smith-form conclusion is assumed. Calling
this ideal Fitt_0(coker M) agrees with the determinantal convention in
[Stacks Project, Section 15.8](https://stacks.math.columbia.edu/tag/07Z6).
This round proves the needed presentation invariance directly rather than
adding a general bundled Fitting-ideal API.

Over a DVR with injective generic branch coordinates, `Length` proves that
actual cokernel length is both the sum of the two ideal orders and the
complete maximal-minor ideal order. Length follows from the earlier proved
uniformizer quotient-length theorem and product additivity.

## Sharp raw bound and exact rank

`Bound` proves that one of the two evaluation ideals is the unit ideal on
any local unit-separated chart. The other ideal contains every difference
among the seven labels outside the opposite anchor. There are 21 such pairs.
DVR divisibility bounds their valuations below by the ideal order, giving

    42 * order(I_6(M_all)) <= valuation(branchDiscriminant).

The discriminant is precisely the product of all 28 squared differences.
The ideal-order theorem even permits colliding generic coordinates and
infinite orders. Its finite-length corollary requires generic injectivity.
This is a raw chart bound, not a stable-boundary estimate.

`Rank` proves all three field strata over arbitrary fields:

* All coordinates coincide: rank 4.
* Exactly a 7+1 value partition: rank 5.
* Every other configuration: rank 6.

The definitions AllSame and SevenOne express those patterns with equalities
of labels; the results do not follow from finite-field sampling.

## Same four Pryms through disjoint pair collisions

The fixed packet is the existing `PrymBoundary.fourPacket`: its two six-column
blocks represent precisely the four Pryms in the manuscript. No auxiliary
Prym is added. `AtMostTwo` states that no coordinate value occurs at three
different labels.

`Minors` proves universal determinant identities. `Field` uses a seven-case
atlas: no shared quadratic root, four choices of one shared root, or the
two possible shared-root matchings. Each case supplies a nonzero six-column
minor of the fixed packet. Quartic nonvanishing is deduced from AtMostTwo.
The proof is valid in every field and does not assume the requested rank.

`Local` lifts the resulting nonzero residue minor to a unit minor in any
local ring and constructs preimages. Therefore the fixed packet is
surjective and its maximal-minor ideal is the unit ideal whenever its
residue coordinates satisfy AtMostTwo. The algebra does not require 2
invertible; that exclusion belongs to the geometric interpretation.

The displayed two-collision minor is proved over every commutative ring:

    D_mix = (a_0-a_2)(a_0-a_5)(a_1-a_5)(a_1-a_6)(a_1-a_7).

Its five unit factors imply surjectivity even when the two whole-pair
minors are nonunits. The selection uses only the existing four blocks.

`stable_four_surjective` transports the matrix result through explicit
source and target linear equivalences and a multiplication coordinate
identity. These realization hypotheses assert bases and multiplication
coefficients; they do not assert rank, surjectivity or a final lattice index.

## Exact counterexample and normalization

`Counterexample` proves over any commutative coefficient ring that the
coordinates (0,7,14,21,28,35,42,1) have evaluation ideals (7) and R, and
constructs the full cokernel equivalence to R/(7). Thus over Z_7 its raw
length is v_7(7)=1. The preceding round already proved the selected bistar
minimum 3 and the mixed determinant -42. The script independently checks
integer Smith diagonal (1,1,1,1,1,7) and discriminant order 42.

`Normalization` proves the rescaling identity, the special affine polynomial
z-z^7, its derivative 1 and a coprimality certificate, plus the simple root
at infinity. It also proves the squared-separation node identity. `Length`
proves that a unit times the squared separation has twice its valuation.
These are algebraic certificates, not a construction of a proper curve.

## Standard geometric inputs and exclusions

Following the user's agreed convention, the double-cover adjunction bases,
smooth/nodal proper-model interpretation, stable Prym pullback--norm
comparison, extension to Neron models and integral lattice transport are
standard geometric realization inputs. This round does not construct those
schemes or formalize those foundational theorems. In particular it does not
independently construct the potentially-good model over Q_7(sqrt 7), define
its stable delta invariants, or prove their vanishing from a scheme model.

The algebraic and stable-transport theorem covers simultaneous disjoint
pairs with arbitrary depths once the stated nodal stable bases are supplied.
The genus/count assertions for the stable special fibres and the global
formula delta_0=2 sum depths, delta_1=0 remain geometric interpretation of
that chart, not new Lean constructions of dual graphs or boundary divisors.
There is no new height, metric, BMY or abc theorem. Three-point/nested
clusters, separating degenerations, changes of quotient model and
characteristic-two geometric charts remain outside the result.

Relevant external inputs are the hyperelliptic Prym comparison in
[Lahoz--Naranjo--Rojas](https://arxiv.org/abs/2106.08683), and integral model
comparison in Cais's [de Rham structures](https://arxiv.org/abs/0806.2688)
and [canonical Neron extensions](https://arxiv.org/abs/0909.1849). These
references motivate the realization interface and are not added as Lean
axioms or used to assume the final surjectivity statement.

## Verification

The preserved script ran with Python 3.14.7 and SymPy 1.14.0. All 26 check
groups passed, including 2292 partial-matching field tests, 48 unequal-depth
double-collision tests, 36 Smith/CRT checks and 22 partition tests. These are
supplementary exact checks; the universal algebraic theorems are Lean proofs.

The fresh audit lists every new theorem and both constructed cokernel
equivalences. It permits only propext, Classical.choice and Quot.sound.
Final build, source scan, audit receipts and source/proof hashes are recorded
in `prym-mixed-validation.json`, `prym-mixed-axioms.log` and
`prym-mixed-hashes.json`.

Verified: full `lake build` passed (8834 jobs); all 81 fresh axiom receipts
passed; the source scan passed (808 Lean files); all 26 supplied exact check
groups passed; and `git diff --check` passed. The new proofs use no sorry,
custom axioms, native_decide or unsafe shortcuts.
