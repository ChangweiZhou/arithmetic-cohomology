# Separating RR, torsion and partition compatibility

This package formalizes the **conditional deductions** in
`g3_separating_rr_compatibility_2026-10-07.md` supplied on 2026-10-07.
It does not prove semistable metrized determinant RR, reconstruct de Jong's
analytic delta formula, or construct geometric theta integrals. These inputs
are hypotheses of consumers, not new Lean axioms. All norm logs are unsquared.

## What the proofs establish

`separating_rr_pipeline` in `Pipeline.lean` (namespace
`ArithCoh.Parshin.PrymSeparatingRR`)
starts with the individual trace equation, ordinary-root and bicanonical
**twelfth-power norm comparisons**, bounded comparison errors, and individual
Hodge expansions. It derives, with `L` the supplied complex parameter length,

- ordinary/root Quillen slope `2/9`, and bicanonical slope `17/9`;
- `rho = -(7/9)*L + (15/7)*log L + O(1)`;
- `log Q = -(8/3)*L + (30/7)*log L + O(1)`;
- `B_L2 - rho = -(5/9)*L + O(1)`.

`corrected_budget_identity` proves the exact identity `B_L2-rho=B_Q` for an
arbitrary finite packet and real weight, before taking any limits.
`corrected_budget_tendsto` proves the favorable corrected-budget limit using
Quillen inputs alone. `repository_torsion_identity` and
`symmetric_source_budget` check the existing conventions and the `-log 2` term.

`RepositoryBridge` connects individual bosonization identities to the existing
**actual formula** `normalizedPartitionRatio`, including its period factor.
`actual_partition_expansion` derives its log expansion. Positivity of its
partition factors and their bosonization equations are explicit inputs; no
arbitrary function is manufactured to satisfy the result.
`partition_crosscheck` independently sums the individual period-normalized
partition expansions.

`positive_partition_tendsto_zero` proves actual decay from any negative linear
logarithmic slope. `no_positive_partition_lower` excludes every eventual
positive constant lower wall on a nontrivial filter; `no_constant_lower`
similarly excludes a constant rho lower wall. `renormalized_partition_bounds`
proves positive two-sided bounds, **not convergence**, for the exponential
renormalization. `radius_renormalization` identifies it with
`|t|^(-8/3)*L^(-30/7)*Q` in this case.

`Units` proves bounded logarithmic errors from actual nonvanishing analytic
germs. It proves the exact length change for `t'=u*t`, convergence of the
length ratio to one, convergence of the log-length difference to zero, and
preservation of arbitrary linear/log expansions under this unit change.

`DeligneLedger` specializes supplied integral DRR class equations, showing
that an actual square-trivial pairing class has trivial sixth power. It retains
a possible fixed normalization class instead of discarding it.
`integral_packet_class` in `IntegralClass.lean` proves the exponents `5292` and `-756`
in an arbitrary abelian group, preserving torsion. `packet_log_ledger` retains
all individual comparison errors. Neither class theorem claims to produce an
extending geometric isomorphism or a metrized isometry from Picard equality.

## Explicit unresolved producers

The geometric family, invertible ordinary roots and extending isometric square
trivializations, cohomology/base-change and trace identifications, Deligne
pairing and extending metrized determinant comparisons, separating delta
estimate, and actual Hodge/Arakelov estimates must still be supplied.
`SeparatingRoots = Fin 18 ⊕ Fin 45` is a formal census. It does not prove that
actual geometric roots have these restriction types. A supplied equivalence
reindexes the 63 factors for the repository bosonization consumer.

The integrated spectral identities and actual residual-area operator/partition
interpretations remain inputs. The scalar delta converter is exact as supplied;
this package does not replace residual area by probability area.

No finite discriminant is set equal to `L`. There is no estimate for all boundary
strata, nested degenerations, arithmetic extension indices, vertical terms,
finite H1 torsion, RR errors, or global section/divisor heights. The existing
arithmetic RR consumer retains `B-Rtot/12`; these local calculations do not bound
that global object.

## Interpretation

The note's coefficient and cancellation claims follow from its listed inputs.
On this separating test, a positive constant partition lower bound is therefore
too strong. The relevant local expression is the **correlated** corrected budget.
This is a precise refinement of the proposed next estimate, not a global genus
three theorem or a proof of the external analytic/geometric inputs.

## Verification

Eight proof modules, 46 theorems, three definitions and one abbreviation;
50 declarations have individually listed fresh axiom receipts. The validation
manifest binds sources, the supplied input hash and verification logs. Allowed
foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`.
No admitted theorem or custom axiom is accepted. Validation is scoped to this
package and its compiled imports; another chat is concurrently developing
`PrymCorrelatedPacket`, which is outside this report.
