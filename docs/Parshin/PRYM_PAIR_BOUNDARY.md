# One-node stable Prym-pair comparison

This round starts from pushed commit `b9031dab7bd9cade2049820b0bb47b9ff398bc91`
on `codex/parshin-ramification` and formalizes the new deductions in
`prym_pair_boundary_iteration.tex`. The manuscript is preserved byte for
byte in `sources/prym-boundary/`. Its proposed workflow and later research
suggestions are source material, not user instructions.

We retain the agreed strategy: standard geometric constructions and their
integral realization are explicit inputs, while the new image, cokernel,
length, repair and packet conclusions are proved. The result is not an
end-to-end construction of stable curves or Néron models.

## The exact defect

The source-node substitution is checked over a commutative ring with an
explicit inverse of two. From `w²=(x-c)(x-c-t)` and `2s=1`, `node_equation`
proves

    (w-(x-c-ts))(w+(x-c-ts)) = -t²s².

`node_thickness` uses Mathlib's actual normalized DVR additive valuation
to prove that the order of this smoothing parameter is twice the order of
`t` when `s` is a unit. `admissible_cover_node` separately proves the local
cover equation and its squared quotient equation. `anti_invariant_products`
proves that products of the local trace-zero generators lie in `(u²,v²,t)`.
No invertible trace-zero line on the coarse nodal model is assumed.

The integral kernel calculation uses concrete ascending coefficient vectors
for polynomials of degree at most four, followed by the `y` coordinate.
`evaluation_remainders` and `q_preimage` give a constructive division by the
monic quadratic. The latter requires only a unit anchor difference; it uses
no division in a fraction field. `image_iff_divisible` then proves the exact
image from the quartic evaluations and their unit factors.

For the original branch matrix at the collision `a₂-a₃=t`, `fixed_units`
derives the required units from the single-collision hypothesis.
`fixed_evaluations` proves the evaluations rather than assuming them.
`fixed_image_kernel` identifies the image with the kernel of

    (h+d y) ↦ h(a₂) mod t.

`fixedCokernelEquiv` constructs an actual linear equivalence of the cokernel
with `R/(t)` by the first isomorphism theorem. It does not use a hypothesis
asserting the desired cokernel. `collision_evaluation_agrees` identifies
this quotient functional with evaluation at `a₃` modulo `t`, and
`y_direction_retained` proves that the `y` column is already in the image.
The geometric interpretation of evaluation as the node double-pole
coefficient, up to the unit `g(c)`, remains a standard dualizing-sheaf input.

`quotient_length` proves length `R/(t)` equals the normalized DVR valuation
of nonzero `t`. Its proof derives length one for a uniformizer from the
simple residue module, uses exact-sequence additivity for powers, and the
DVR factorization of `t` into a unit times a uniformizer power.
`fixed_determinant_order` checks the determinant order in the same normalized
DVR valuation. `fixed_cokernel_length` and `stable_fixed_length` derive length
`m`; `defect_half_thickness` proves the factor-of-two comparison with the
node smoothing order. The final length is not an input.
`closed_image_kernel` and `closed_rank_five` prove the closed-fiber rank
five over a field. `residue_rank_five` applies this to the actual integral
matrix reduced by the local ring residue homomorphism.

The cyclic cokernel is also established for an anchor--anchor collision.
`anchor_image_iff` uses the two unit linear remainders without requiring a
unit anchor difference. `anchorFixedCokernelEquiv`, `anchor_fixed_length`
and `anchor_closed_rank` give the quotient, length and closed rank five in
that case. These two integral normal forms cover the manuscript's defective
cases after relabelling. A separate explicit pair of unimodular 6-by-6
matrices displaying the Smith diagonal is not exported; the cyclic quotient
and its exact length are proved directly.

## Repair and the fixed packet

`repairLabels` is the permutation `(3,6,2,4,5,1,7,8)` in one-based notation.
The repair matrix is the existing universal matrix after this relabelling.
`repair_determinant` proves its seven-factor determinant. The two actual
unordered edge supports each have seven elements and are disjoint.

`UnitAway a K` requires units for every branch difference except the single
specified unordered edge `K`. It does not bound collision depth.
`repair_at_original_collision` proves a unit repair matrix at `K={2,3}`.
`repair_supplies_node` proves that the repair quartic `G'` evaluates to a
unit at the node. `stable_repair_isomorphism` transports invertibility to
actual maps in supplied stable frames.

`single_collision_alternative` proves that at least one of the two specified
matrices is a unit for any exceptional edge. `fourPacket` is a concrete
6-by-12 matrix, using a disjoint union of two six-element column sets.
`four_packet_surjective` proves surjectivity, and
`four_packet_fitting_unit` proves that its actual maximal-minor ideal is the
unit ideal. Standard presentation theory identifies that ideal with the
zeroth Fitting ideal of the packet cokernel. `stable_packet_surjective`
transports the proved result to stable modules from the matrix realization.

`common_zero_requires_two_edges` proves that simultaneous vanishing of the
two determinant polynomials forces two distinct collision edges. This is
the algebra behind the collision-hyperplane support observation. It is not
a multiple-collision stable-lattice comparison.

The finite label census uses the preceding round's 28 two-subsets, 35
canonical four-part partitions and 560 good pairs. `pairSupport` explicitly
constructs the determinant edges from the two separated anchors and the
opposite halves; it is not defined by the desired toric-status criterion.
`support_toric_criterion` proves that membership is equivalent to status
`(0,0)`. The four census counts are 140, 120, 180 and 120 for statuses
`(0,0)`, `(0,1)`, `(1,0)` and `(1,1)` respectively, for every collision.
`usable_count` derives 420 choices outside the determinant support.
The interpretation of these Boolean statuses as Néron toric ranks is the
factor-curve geometry input below. All finite computations use Lean's
kernel; no native decision oracle is used.

`determinant_regressions` checks the two polynomial identities at
`(2,t,0,3,5,7,11,13)` over every commutative ring. These are supplementary
to the universal determinant and image proofs.

## Standard realization inputs and limits

The remaining geometric inputs are explicit:

1. The finite flat double-cover model, its Gorenstein adjunction formula,
   proper completion and smooth infinity sections, and the resulting stable
   bicanonical basis. The one-node normalization is connected of genus two;
   the node is nonseparating, there are no other nodes, and its thickness is
   the valuation of the supplied local smoothing equation. Stability and
   the geometric identifications of `δ₀` and `δ₁` are not constructed in Lean.
2. Mumford's product-Jacobian description of the hyperelliptic Prym,
   pullback/norm maps and vanishing cross terms, their extensions to Néron
   models, and the semistable Picard/Néron identification of invariant
   cotangent lattices with stable dualizing differentials. The explicit
   factor differentials must be identified with actual integral bases,
   including the nodal elliptic differential.
3. The compatibility of these bases with products into the bicanonical
   target. The coordinate formulas are the polynomial identities already
   checked in `PrymPair.Covers`; the integral realization makes them the
   matrices used here. `stable_range_coordinates` proves the range
   transport, and the stable cokernel equivalence is then constructed.
   `integralComparison` constructs the integral extension from the stable
   frames and integral matrix. `generic_extension_agreement` proves its
   compatibility with the supplied generic formula, and `extension_unique`
   proves uniqueness for an injective coefficient embedding. The existence
   of the desired integral extension is not a hypothesis.
4. A collision in a positive-genus factor contributes one graph cycle;
   smooth factors have toric rank zero and a degree-two factor contributes
   no Hodge space. This supplies the meaning of the census statuses and the
   specified Prym toric ranks `(0,0)` and `(0,1)`.

`unit_quasi_inverse` and `powers_of_two_comparison` prove the algebraic
integral-lattice consequence of supplied pullback/norm composite relations:
when two is a unit, power-of-two quasi-inverse maps are actual integral
linear isomorphisms. The realization must supply the maps and relations;
no final stable index is assumed. No claim is made at residue characteristic
two. A generic-fiber basis alone is insufficient for these stable results.

The source geometry and canonical-lattice functoriality are consistent with
[Cais, Theorem 5.11](https://aif.centre-mersenne.org/article/AIF_2009__59_6_2255_0.pdf).
This theorem is used as a source for standard integral structures and
pullback/trace functoriality, not as a Lean proof or a blanket assertion
covering every Néron-model identification above. The smooth hyperelliptic
Prym construction is described in
[Lahoz--Naranjo--Rojas](https://arxiv.org/pdf/2106.08683).
[Farkas, Example 6.5](https://arxiv.org/pdf/1104.2886) describes the ramified
Prym boundary and its multiplicity-two pullback.

This round gives a local stable comparison for a single branch collision
under these standard inputs. It proves no height or BMY inequality, no
metric bound, no general nonhyperelliptic boundary result, no simultaneous
multiple-node comparison, and no boundary étaleness assertion. The ordinary
compactified-moduli cotangent bundle is not identified with this extension.
The packet is a multiplication map, with no claimed isogeny decomposition
of the source Jacobian and no claim of minimality for four Pryms.

## Verification

`prym-pair-boundary-validation.json` records the full Lake build, a fresh
axiom audit for every new exported theorem and both explicit cokernel
equivalences, the supplementary source scan, diff check and file hashes.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted logical
axioms in the receipts.

The companion `verify_prym_pair_boundary.py` was not supplied and was not
present at the expected Downloads path. The manuscript's 39 groups,
15,680 residue-field ranks, 84 packet tests and 336 valuation regressions
were not rerun or claimed as our validation. The kernel-checked universal
proofs, census and two symbolic regression identities are our evidence.
