# Checked compact-chart L2 multiplier compatibility

Checked on 2026-10-16; producer completed 23:52:06 UTC, focused audit completed
23:52:20 UTC. Root independently accepted the evidence at 23:52:59 UTC.

## Exact mathematical scope

For a compact set K in the complex plane and a coefficient a continuous on K,
`chartL2CompactMultiplier` is a bounded complex-linear operator on the actual
`ChartL2` space. Almost everywhere its value on u is
`K.indicator a * u`; it vanishes off K. If a is nonzero on K and u is supported
there almost everywhere, multiplication by the reciprocal recovers u.
Compactness here belongs to K; compactness of the operator is not asserted.

All five public declaration names and signatures are preserved. The
coefficient boundedness, support and reciprocal-recovery proof bodies are
byte-identical. The implementation and its pointwise-formula proof replace
the unavailable `Mathlib.MeasureTheory.Function.Holder` / `holderL` wrapper
with existing `MemLp.mul'`, `toLp`, pointwise complex linearity and
`Lp.norm_le_mul_norm_of_ae_le_mul`. No general Hölder theorem is reproved,
no hypotheses are added, and no heartbeat limit is changed.

## Verification and provenance

The changed producer and focused audit each passed their own-header setup and
compiler calls with exit code zero. Both compiler stderr files are empty;
setup stderr contains a replayed existing ChartForms unused-simp warning.
The exact audit reports only `propext`, `Classical.choice` and `Quot.sound`
for each of the five declarations. All 14 producer artifact facets, source,
configuration, setup, log and terminal hashes were rechecked before packaging;
compiled artifacts are not part of this publication.

The first adapted-source gate passed. Its earlier source-review header was
a chronological “local uncompiled candidate” status; the later executed
terminal and root acceptance supersede that status for this source only.
The original blocker was absence of the four packaged Holder runtime facets
from the pinned official manifest. No acquisition or extraction was attempted.

The active project closure is exactly 12 sources: this producer, its focused
audit and ten existing sources. Those ten sources are byte-identical to the
remote parent and have individually executed, successful producer
qualifications from 23:24–23:46 UTC on this date. The compact receipt lists
each source, accepted receipt, own terminal/log and verified 14-facet family.
This aggregate records producer qualification, not a new declaration-wide
axiom audit or a complete branch build. No unchanged source copies are added.

Original source SHA256:
`91aa96d7301bb5211ad48d0045004c08fedce1268a2e9210824ff59d7b6f699d`.
Checked source SHA256:
`0aa299f60a30933b8eebd31517b8380048047ded941543640937d609a685d93a`.
Gate terminal SHA256:
`781bd9b8fcf0db3f313b97e318ab68d6d28828eb13f669b5dfcec03f9cf23593`.

## Remaining gap

This is a local analytic prerequisite for T04 in the
[hostile-bisection memo](../FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md).
T04 remains open: actual finite-dimensional H0, the measured L2 unit ball,
determinant-volume form and its normalization still need their checked join.
The separate ActualH0Volume draft remains local and uncompiled and is not
published here. Canonical Arakelov measure, determinant-metric construction,
the memo's C01–C03 obligations, and full arithmetic Riemann–Roch are not
discharged by this result.

The existing memo and its provenance update are preserved exactly on parent
`eeeca68804fab256a4313b497b3be1b373958501`. The
[active ledger](../FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md)
contains the dated prerequisite update. See the
[compact receipt](../../verification/faltings-chart-l2-compact-multiplier-20261016/CHECKED_RECEIPT.json)
and [exact audit output](../../verification/faltings-chart-l2-compact-multiplier-20261016/ActualH0ChartL2CompactMultiplierAudit.log).
