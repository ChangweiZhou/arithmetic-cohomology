# Temporary integration for Aristotle

Branch: `codex/temp`. Local checkout: `/Users/pencilbard/Documents/arithmetic_temp`.
This branch is temporary and may be retired after accepted integration.

## Status

**Source integration candidate; not a verified full-repository build.**
All six current remote topic heads and main are ancestors of this branch.
Frozen input commits and all 207 conflict selections are recorded in
[TEMP_BRANCH_2026-10-13.json](TEMP_BRANCH_2026-10-13.json).
Original topics, main, and uncommitted work in other checkouts were preserved.
No separate Claude remote branch exists in this fetched snapshot; previously
integrated Claude contributions travel with their topic histories. The retired
Parshin checkout and its uncommitted drafts were not added as another topic.

## Reconciliation

Owning Faltings, Wentworth and Jorgenson versions were selected in their topic
conflicts; DRR scoped degree interfaces and module/export facades were retained.
Mumford RelativeCanonical and Divisor conflicts use its topic versions. Existing
main node instance and branch-swap repairs were preserved byte-for-byte. DRR's
integral cone API is split into IntegralConeSplittingCore and
IntegralConeTransportCore with a compatibility facade. Shared infrastructure
choices are provisional until dependent modules pass focused checks.
No blanket claim is made that branch ancestry preserves every competing file
version. Every conflict choice is reviewable against its two original parents.

## Known acceptance blocker

`RequestProject/DRR/Divisor/OriginalForcedQuotientConnectingNaturality.lean`
imports missing `RequestProject.DRR.Divisor.OriginalTwoOrderKernelFiniteComparison`.
This source already declares itself UNCOMPILED in the DRR snapshot. No substitute
proof, axiom or empty module was inserted. The source owner must supply its actual
dependency or explicitly quarantine the draft and dependent drafts from build
targets. The broad Lake glob includes these sources, so a full build cannot yet
be accepted. The static scan found no Lean merge-conflict markers and exactly
this one absent local import among 6,688 tracked Lean sources.

## Verification and next gate

Existing focused receipts are historical evidence for their exact source and
dependency configurations. They do not verify this merged tree. No full Lake
build was launched. The new folder has no populated `.lake` directory; Aristotle
must provision dependencies using the pinned Lean/mathlib 4.28.0 configuration.

Next: review the recorded conflicting interfaces, resolve the draft dependency,
run relevant focused checks with isolated outputs, then coordinate one full build
and recursive axiom audit. Keep torsion, signs, integral lattices and metric
normalizations explicit during semantic review. Until then use this checkout for
integration work, not as an accepted theorem release.

To obtain it on another machine:

```sh
git fetch origin codex/temp
git switch --track origin/codex/temp
```

Do not merge it into main or delete the original topics merely because these
source-level checks passed. Retirement should follow accepted integration.
