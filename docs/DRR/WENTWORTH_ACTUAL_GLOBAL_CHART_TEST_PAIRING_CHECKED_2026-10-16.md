# Actual global chart-test pairing checked

The actual global lift of a compactly supported chart test now has an exact integrated pairing against every actual smooth global line section. The formula is a single planar Lebesgue integral of `(A.weight * H.weight) * conjugate(test) * originalCoefficient(section)`. Its diagonal is the corresponding area-metric weighted chart norm.

The proof transports each actual finite partition summand into the selected chart using the genuine complex Jacobian and coefficient-metric transition law. Zero extension and physical support justify restricting to the overlaps. Compact support gives the needed integrability; the actual partition sum-one identity then removes the finite sum. The partition is eliminated for these chart-test formulas only.

## Checked evidence

Session 59714 passed the original `ComplexFibreGlobalChartTestPairing` producer and focused audit4 on 2026-10-16, finishing at 04:56:21 UTC. All four exact audit reports contain only `propext`, `Classical.choice` and `Quot.sound`. The unchanged limits were 180 seconds, 6500 MiB and one thread per target, with first-failure stopping. The release record is clean.

The 118-source closure contains the producer, audit and 116 previously accepted input families with 1,624 retained facets. All 117 non-audit source files and all three configuration files are byte-exact at parent `64ef59b26dbe14dc0ee2d95fee92dd856857e8e9`. The original producer already exists there unchanged; this publication adds its focused audit rather than rewriting checked sources. Metadata reconciliation verified 11,325 resolved artifacts. It reused the successful setup after narrowly correcting a name-filter false positive on two pinned official tactic helpers; no additional Lake call or project-exclusion relaxation was needed.

See the [receipt](../../verification/wentworth-actual-global-chart-test-pairing-20261016/receipt.json) and [full audit output](../../verification/wentworth-actual-global-chart-test-pairing-20261016/audit.log). Publication preparation ran no compiler, and no whole-branch build is claimed.

## Remaining hypotheses and joins

The endpoint retains supplied actual finite frame partition P, smooth positive area density A, smooth positive coefficient metric H and generic relative smoothness hSmooth. It does not choose a prescribed physical or Arakelov normalization, normalize total mass, or assert unrestricted partition independence. Completed L2, closed or weak adjoint domains, physical Green/RQ, cohomology and determinant comparisons remain separate. Existing explicitly uncompiled compatibility facades are unchanged and excluded.
