# Geometric determinant producers for the Prym packet

This iteration connects the existing corrected Prym packet to Sparkie's accepted
integral determinant producer. The finite determinant lattices of the coefficient
sheaves are now constructed from an actual geometric finite cohomology model.
The global arithmetic upper inequality remains open.

The package is `RequestProject.Parshin.PrymProducerBridge`. Its three proof
modules extend the preceding [corrected packet](PRYM_CORRELATED_PACKET.md)
without changing that package or its frozen validation files.

## Accepted S6 sources

The entry point is `RequestProject.SerreLambda.ArithmeticSerreCanonical` from
the published `iteration-10-sparkie-s6-serre-lambda` branch at
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`. Its project-source dependency closure
has 540 modules: 407 already present with identical bytes and 133 imported
verbatim. No existing source was replaced and no Git branch was merged.
The [source provenance manifest](PRYM_PRODUCER_BRIDGE.s6-backport.json) records
every source hash, original Git blob and whether the source was newly imported.

This uses accepted fixed-embedding S6 construction and naturality. It does not
claim independence from the chosen projective embedding, geometric Deligne
pairings, Hermitian metrics, or arithmetic Riemann--Roch. Later unaudited
Dolbeault drafts are not inputs of this package.

## Actual coefficient sheaves and integral packet

For an actual `LCIProjectiveFlatRelativeCurve K`, `IntegralProducer.lean`
constructs the sheaves

    L2 = omegaAdj tensor omegaAdj,
    Leta = omegaAdj tensor eta.

Their local rank-one proofs follow from actual local frames of the adjunction
line and the supplied honest coefficient lines. The determinant modules are
the actual `arithmeticLambdaLine C L hL` produced by the chosen geometric finite
model. Each is invertible, finite and projective over the ring of integers, and
has rank one after base change to a local ring. No global integral basis or
principal-ideal assumption is made.

The integral packet is the literal heterogeneous tensor module

    HQ = lambda(L2)^63 tensor product_eta lambda(Leta)^(-6).

Its Picard formula is derived from that module. Original sheaf isomorphisms
induce determinant and packet transport maps. The canonical normalized S6
Serre map is natural for the supplied coefficient-sheaf isomorphisms and transports the packet
with the dual evaluation in the correct contravariant direction.

The 63 coefficient lines are supplied inputs. This construction does not
produce the nontrivial two-torsion cover, certify the root labels, or construct
their compactified extensions. Rank-one torsion-free coefficient sheaves on a
nodal coarse model need not be locally free; they require a suitable line-sheaf
model or a separate extension and descent argument before this adapter applies.

## Exact fractional coordinates and sections

`FractionalProducer.lean` uses Mathlib's multiplicative equivalence between
invertible submodules of the number field and invertible fractional ideals. It
retains the underlying submodule exactly. For the actual two-term finite model,

    I_lambda = I_det(P0) * I_det(P1)^(-1).

The actual integral determinant module is linearly equivalent to this lattice.
It is not replaced by a freely chosen fractional ideal or merely by its Picard
class. The degree-one lattice is retained, including integral information that
would not follow from vanishing of generic H1 alone.

A log metric is supplied on the generic coordinate one under this exact
equivalence. The resulting metrized fractional line has that actual lattice and
the specified metric. A nonzero actual determinant element gives a nonzero
number-field coordinate in the retained lattice. The already proved
number-field product formula gives its exact finite-minus-infinite section
degree identity.

Nonzero determinant elements in every constituent give one global rational
packet section

    sHQ = x2^63 product_eta (xeta^(-1))^6.

Both its finite cost and archimedean log norm have coefficients 63 and -6.
The inverse factors are rational sections; they are not asserted to be integral
dual sections. The fractional packet lattice agrees with the product of the actual
integral determinant lattices before conversion to fractional ideals.
The constituent coordinate equivalences and this fractional product formula
are proved; a coordinate equivalence for the entire heterogeneous tensor
module is a separate small adapter and is deferred from this snapshot.

## Corrected RR consumer

`RRConsumer.lean` forms the fractional packet from the above actual bicanonical
and twisted finite determinant lattices. It retains the supplied pairing lines `Veta`,
constant line `U` and individual RR error lines:

    C = HQ^12 tensor (product Veta)^36 tensor U^315
        tensor epsilon2^(-63) tensor (product epsiloneta)^6.

The module computes both its finite lattice and its archimedean metric with
the same powers. Each individual RR comparison, if provided for these actual
producer lines,

    12 deg lambda(L2)   = 13 W + D + deg U + deg epsilon2,
    12 deg lambda(Leta) =    W + D + 6 deg Veta + deg U + deg epsiloneta,

then yields by the established cancellation theorem

    deg C = 441 W - 315 D,
    W <= 3 D + H iff deg C <= 1008 D + 441 H.

The final degree identity is derived; the individual geometric RR identities
remain explicit inputs. The corresponding common-section Petri estimate is an
explicit outstanding premise of the height consumer. No global positivity or
new arithmetic BMY theorem is obtained by constructing these finite lattices.

## Metric coordination and the next geometric comparison

The collaborating chat has checked `PrymGramMetricAdapter` using actual full
Hermitian Gram matrices of supplied finite-dimensional complex inner-product
spaces. Their identification with geometric H0 and H1 remains external. The
two-degree determinant norm retains the degree-one determinant inversely, with
the square root required to turn Gram determinants into unsquared norms.
Actual basis changes and rational coordinate changes are tracked explicitly.

Its `ofCohomologyGrams` or `ofCohomologyBases` constructor can take the exact
fractional lattice produced above. The metric supplied to our adapter is the
same Gram log norm plus the determinant-comparison correction. This gives a
literal shared arithmetic-line interface, without identifying a supplied
inner-product space or basis with the geometric cohomology of the coefficient
sheaf.

This is useful metric input for the finite producer, but its cohomology frame
must be compared to S6's finite-model determinant coordinates. A finite complex
can contain acyclic blocks, so the determinant of its cochains is not identified
with the determinant of its cohomology without the actual determinant comparison
and its differential factor. That comparison correction is supplied and retained
explicitly by the collaborating adapter. Quillen regularization, geometric cohomology
realization, and arithmetic RR are still separate steps.

The next focused geometric task is therefore to construct and measure that
finite-model-to-cohomology determinant map for an actual coefficient line. The
remaining global mathematical target is still the combined Petri section cost
bound in the corrected-packet report. Local detector identities alone do not
prove it.

## Verification

The three adapter modules expose 63 named receipts: 38 theorems, 22 definitions
and 3 instances. The accepted S6 import audit also checks the dependencies of
3,038 loaded kernel constants across all 133 imported modules, as documented
in [the S6 audit report](PRYM_S6_IMPORT_AUDIT.md).

The integral and fractional producer focused builds passed with 8,567 and
8,456 jobs respectively. The integral producer log retains a diagnostic from
Lean's optional library-suggestion exporter: its internal normalization hit
the default heartbeat limit after theorem elaboration. The target nevertheless
completed successfully and emitted its compiled module. The fresh named axiom
audit checks proof dependencies independently of that editor metadata.

The [validation manifest](PRYM_PRODUCER_BRIDGE.validation.json) records the final
build, fresh named axiom audit, source gate, frozen older-package hashes and
source provenance checks. These checks certify the producer adapters and their
conditional consumer, not the unconstructed root family, geometric metrics,
individual RR comparisons or global upper estimate.

The combined focused integration build passed with 8,630 jobs. The shared full
repository build passed with 9,196 jobs, the fresh named audit passed 63/63
receipts, and the source gate passed all 1,170 Lean files. All 53 older frozen
files and all 540 accepted S6 source hashes match their recorded bytes.
The fresh audit evidence is the first compilation of the audit after all proof
sources froze; its raw setup-aware trace and receipt extraction are preserved.
