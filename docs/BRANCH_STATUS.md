# Jorgenson branch status

Updated 2026-10-12 for `jorgenson/branch`. Reviewed source snapshot:
[`6504e078`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/6504e078a3965b8ad809fa7671128f17d0740c52).
This page is the branch's current navigation and proof-boundary summary;
dated reports remain historical evidence.

## Start here

1. [Latest involution, integral-shear and parity frontier](Jorgenson/FORWARD_INVOLUTION_SHEAR_PARITY_20261011.md).
2. [Unshifted infinite theta factorization](Jorgenson/FORWARD_HUMBERT_INFINITE_TSUM_20261011.md).
3. [Theorem 2.4 separating-node correction](Jorgenson/THEOREM24_SEPARATING_COUNTEREXAMPLE_20261011.md).
4. [Proposition 2.2 inverse-polarization rate correction](Jorgenson/FORWARD_PROP22_INVERSE_RATE_REPAIR_20261011.md).
5. [Metric conventions and source reading notes](STAGE1B_METRIC_REFERENCE_JORGENSON.md).
6. [Checked all-integer-shear theta milestone and exact receipts](Jorgenson/INTEGER_SHEAR_KERNEL_MILESTONE_20261012.md).
7. [Full-paper endpoint bisection and first missing producers](Jorgenson/END_TO_END_BISECTION_20261012.md).

## Evidence boundary

The 2026-10-12 integer-shear milestone now has a successful five-module
focused build, nine standard-only transitive axiom reports, and two checked
regression examples. Its exact source manifest supersedes historical
draft/uncompiled headers only for those five files. It proves the full
shifted outer-`tsum`/Fubini transport for every integral shear.

Other forward candidates retain their existing evidence status. Independent
symbolic/numerical checks are not kernel receipts. No full Lean-certified
Theorem 2.4, actual compact homology A-cycle action, or meeting of forward
and reverse proofs is established. The first 2,300-root permitted build
stopped on a memory allocation failure in `FiniteChartGluing` after 29 new
compiler passes; it did not pass as a whole. Parshin sources and dependency
closures reaching them remain excluded. The next one-node check stopped
in an older Gaussian prerequisite before reaching the new candidates.
Current checks use small import/declaration bisections and preserve passing
artifacts; another full-scope run is not scheduled under that instruction.

## Current critical path

1. Finish and check the arbitrary-transverse-genus, one-node theta limit. Two applications of dominated convergence suffice; quantitative tail or simultaneous multi-node machinery is unnecessary for the adjacent-genus recurrence. The three new producer candidates remain uncompiled.
2. Produce the actual compact nonseparating family, integral homology/characteristic transport, normalized period comparison and its Schur/coefficient limits. Abstract coefficient identities do not supply this geometry. The explicit genus-two curve is an optional stepping stone, not the arbitrary-genus endpoint.
3. Supply the matched actual scalar/spin determinant limits of Theorems 3.11/3.12 and the genuine elliptic anchor a(1)=0. The flat-torus spectrum and Kronecker-limit evaluation remain missing; a stored `a1_eq_zero` field does not prove them.
4. Prove the sphere spectral evaluation in Theorem 6.3 and identify the actual composite Deligne metric defect. Reuse original Green/residue insertion and constructed zeta scaling with their remaining geometric hypotheses visible.
5. Complete the original metric comparisons in Theorems 7.3/7.4 and the canonical isometry in Theorem 9.2. Full general-rank IC2 data is an additional paper endpoint beyond the rank-one DRR specialization.

The checked all-integer-shear/Fubini identity remains reusable at its exact
receipt, but it does not replace the arbitrary-genus or geometric producers.
A separating node with nonvanishing limiting theta constant has no log-log
term. The inverse-polarization remainder is reciprocal-logarithmic
`O(1/T)`, not `O(|tau|)`. These corrections do not by themselves disprove
Deligne's final constant formula. Section 9's convention/sign question
remains provisional pending actual tensor/dual and norm normalization.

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

