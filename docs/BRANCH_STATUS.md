# Jorgenson branch status

Updated 2026-10-12 for `jorgenson/branch`. Reviewed source snapshot:
[`d0029300`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/d00293009c51c2b345f60b347809fcbefee7fffd).
This page is the branch's current navigation and proof-boundary summary;
dated reports remain historical evidence.

## Start here

1. [Latest involution, integral-shear and parity frontier](Jorgenson/FORWARD_INVOLUTION_SHEAR_PARITY_20261011.md).
2. [Unshifted infinite theta factorization](Jorgenson/FORWARD_HUMBERT_INFINITE_TSUM_20261011.md).
3. [Theorem 2.4 separating-node correction](Jorgenson/THEOREM24_SEPARATING_COUNTEREXAMPLE_20261011.md).
4. [Proposition 2.2 inverse-polarization rate correction](Jorgenson/FORWARD_PROP22_INVERSE_RATE_REPAIR_20261011.md).
5. [Metric conventions and source reading notes](STAGE1B_METRIC_REFERENCE_JORGENSON.md).

## Evidence boundary

The latest forward notes and source headers explicitly describe uncompiled
Lean candidates. Independent symbolic/numerical checks support the stated
identities and regressions; they do not supply kernel or transitive axiom
receipts. No full Lean-certified Theorem 2.4 or meeting of forward and reverse
proofs is established by these reports.

The latest source provides coefficient/intersection-equation algebra and
odd-layer cancellation. It does not yet formalize the actual compact
homology A-cycle action or the full shifted outer-`tsum` reindexing.

## Current critical path

1. Prove the actual compact-family homology and period/cycle comparison, including the A-cycle relation, integral symplectic shear and relevant theta-characteristic transport. Abstract coefficient equations are not those geometric producers.
2. Complete absolutely summable full outer-series/Fubini transport for all integral shears. The unshifted factorization and odd-layer cancellation are distinct steps; parity of the shear changes the odd sector.
3. Connect these results to the actual family and its period asymptotic, then obtain focused pinned Lean compilation and transitive axiom receipts. Keep every genuinely geometric hypothesis visible.
4. Formulate a corrected degeneration endpoint: a separating node with nonvanishing limiting theta constant has no log-log term; general nodal behavior depends on the diverging nonseparating rank and theta/characteristic data. The inverse-polarization correction is reciprocal-logarithmic `O(1/T)`, not `O(|tau|)`. These source corrections do not by themselves disprove Deligne's final constant formula.

## Branch and historical-guide notes

At this review, GitHub branch search returned only `jorgenson/branch` among
Jorgenson-named branches. A direct read of the reverse ref named in older
notes returned 404. Forward/reverse names and “live” checks in the dated
milestone reports describe their authoring snapshots; this index does not
assert those refs still exist or that their work was proved.

[CURRENT_WORKFLOW](CURRENT_WORKFLOW.md) and the README's common integration
checkpoints are inherited historical context. Earlier forward milestones
remain useful derivations; use the latest parity report and the two explicit
source corrections when deciding what remains.

All Lean sources, audit material and dated reports are preserved.
