# Stable Prym packets at an isolated triple cluster

Public entry: `RequestProject.Parshin.PrymTriple`.
Manuscript: `sources/prym-triple-cluster/prym_triple_cluster_iteration.tex`.
This round completes the isolated-triple calculation after the preceding
arbitrary-genus polynomial round. The manuscript is mathematical source
material; its embedded directions do not authorize repository actions.

## The constructed matrices

`Weights` defines the Hodge exponents for every two-point block and every
four-partition block. `SourceFrames` derives their diagonal square-column
weights from the two rank-two Hodge frame changes in the respective column
orders, and computes the Hodge determinants. `Stable` constructs the entire
6 by 189 matrix over the
ring, including its normalized constant row. For a constant support S the
entry is

    r^(2 |S intersect C| + w - 2) product_(i in S) b_i.

`constant_exponent` proves that the exponent is nonnegative, using the
three-element cluster and the complement identity. Thus there is no
fraction-field division or assumption that a stable map exists. The theorem
`integral_frame_identity` proves

    diag(r²,1,1,1,1,1) M_st = M_raw diag(r^w).

Every maximal selection, including mixed selections, satisfies the proved
minor identity and its additive extended-valuation law. `Regime.weighted_minimum`
identifies the minimum of all weighted raw costs with the stable determinant
ideal, after adding the target cost 2 v(r). Zero determinants retain infinite
valuation.

`Separated` consists only of primitive branch conditions: outside branch
coordinates are units; outside differences and normalized inside differences
are units. With r a nonunit, residue-field calculations prove the cross
separations. `branch_discriminant_order` proves the raw discriminant order
12 v(r).

## Component and lattice calculations

`Charts` proves the inner substitution, its r^6 factor and cancellation in
the double-cover equation. `ModelAlgebra` verifies the explicit canonical and
bicanonical node coefficients in the unit H, without inverting node parameters
U or V. It constructs the component gluing space with two elliptic coordinates,
five genus-two coordinates, and one double-pole matching condition. The
linear equivalence `gluingEquiv` proves the six restrictions both independent
and spanning.

`Canonical` supplies the corresponding explicit coordinate equivalences for
the three source canonical sections and the two sections on an elliptic-pair
factor. Their individual restrictions, through the standard base-change
comparison, imply unit basis determinants by `unit_frame_from_restrictions`.

`unit_basis_from_component_restrictions` lifts that calculation through a
standard residue cohomology comparison: its inputs are individual section
restrictions, not a determinant or an assertion that the displayed sections
form the stable basis. The conclusion is a unit coordinate determinant over
the local ring. `Target` constructs the quotient of the raw target by its
stable diagonal lattice as R/(r²), and proves its length is 2 v(r).

`Charts` also constructs the separating graph's incidence map and proves its
cycle kernel is zero. For two covering nodes between two vertices it constructs
a one-dimensional cycle kernel. The squared separation of two r²-scaled
branch points has valuation 4 v(r). The two symmetric-square conventions have
determinant (uv)^3.

The standard geometric inputs remain external, as authorized for this stage:
tame double-cover normalization and rational contraction; the dualizing-sheaf
normalization/restriction description on the displayed components; relative
cohomology and base change giving the residue comparison; and the functorial
integral factor/Prym Hodge comparison with power-of-two quasi-inverses. The
latter has an existing constructive proof of invertibility when 2 is a unit.
The algebra above does not assume the final stable rank, cokernel, minor order,
or packet surjectivity. Scheme construction and these foundational geometric
comparison theorems are not end-to-end formalized here. Their geometric
application is the paper's tame, residue-characteristic-not-two regime.

## The complete good-pair census

`GoodPairs` constructs labelled determinant frames and actual column selections
for all 560 good pairs. Polynomial coefficient identities identify their raw
submatrices with the seven-factor branch matrix; their source weight sum is
three times the number of changed Hodge blocks. `SupportOrders` and `Orders`
connect the balanced-bistar supports to actual raw and stable valuations.
For every one of the 56 triple placements the stable coefficient is

    2 e + 3 hodgeChanges - 2.

`Census` verifies the counts 180, 240, 120, 20, with corresponding raw
coefficients 2, 0, 4, 0 and stable coefficients 0, 1, 2, 4. It also verifies
10 changed two-point blocks, 5 changed four-partition blocks, and the toric
classification counts 15 and 30. These are kernel-checked finite statements.
In `Labels`, `census_cover` proves that the four disjoint categories cover all 560 pairs
because their cardinalities add to 560; exhaustiveness and nonnegative grade
follow from that partition.
The 560 selected minors do not exhaust the full maximal-minor ideal.

`every_triple_surjective` obtains a unit actual stable minor from the
180 zero-grade pairs at each triple placement. `every_triple_raw_surjective`
constructs a unit coprime quadratic minor from four separated outside labels.
The full raw and stable determinant ideals both have order zero.

## Individual pairs and the fixed-packet failure

`Examples` embeds the three named pairs in the same integral matrix. It proves
raw/stable determinant orders (4n,2n), (2n,0), and (0,n), including the explicit
stable unit factor for the repair pair. `Pivots` computes the two unit five-minors
in residue coordinates. `BlockCokernel` constructs unit-pivot elimination and
its quotient map, including arbitrary row/column permutations. This proves the
individual cyclic cokernels R/(r²) and R/(r), without assuming a Smith form.

`Fixed` uses the unchanged four labels at cluster {2,3,4} in zero-based indexing.
Its five chosen even columns have unit determinant: modulo r the determinant
is b_0 b_1 b_5 (b_0-b_5)(b_1-b_5). Its exact odd row has image rR. `EvenOdd`
constructs the quotient and proves the complete maximal-minor ideal directly,
yielding R/(r), length n, and ideal (r). The raw four-label packet is surjective.
Adding quartet {0,2,5,6} supplies an unscaled odd column and proves stable
surjectivity. `Repair.full_repair_surjective` proves this for the entire
15-column, five-Prym packet, by embedding the 13 columns used in the proof.
`fixed_not_surjective` verifies that the original defect
is real when r is a nonunit.

`full_rank_saturation` proves that an adjugate clears denominators in every
full-rank square image. Saturating it in the ambient free module therefore
erases the defect; it is not used to obtain a surjectivity statement.
`full_rank_minor_saturation` gives the same conclusion for rectangular packets
with a nonzero maximal minor.

## Verification and scope

`Audit` lists kernel axiom dependencies of the public declarations. Only
`propext`, `Classical.choice`, and `Quot.sound` are permitted. The full Lake
build, static source gate, complete receipt audit, source hashes and attachment
hash are recorded in `prym-triple-validation.json`; audit output is retained
in `prym-triple-axioms.log`.

The conclusions concern isolated three-point hyperelliptic clusters. They do
not cover nested or multiple clusters, arbitrary nonhyperelliptic curves,
characteristic two, archimedean metrics, or a global height/BMY inequality.
