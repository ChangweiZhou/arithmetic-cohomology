# CP2 focused Lean verification — fail-fast gate

**Status on 2026-10-11:** The gate and its test harness have been tested locally,
but **no Lean kernel compilation or axiom audit has run** for the recent CP2 files.
Lean/Lake and the pinned Mathlib cache are unavailable in the current sandbox.
This is tooling to expose the first error, not a claimed proof milestone.

Run in a full compatible checkout with pinned Lean 4.28.0 and Mathlib cache:

    python3 scripts/verify_drr_cp2.py --dry-run
    python3 scripts/verify_drr_cp2.py --family nodal --timeout 300
    python3 scripts/verify_drr_cp2.py --family torsion --timeout 300

The gate:

- Checks the transitive **local** import closure, rejects missing sources,
  proof escapes, unbalanced Lean comments, and source changes during verification.
- Compiles targeted nodal or torsion CP2 modules in earliest-first order, stopping at
  the **first failed module**. Each subprocess has a hard 300-second ceiling; on
  timeout its entire process group is killed to avoid leaving Lean workers running.
- Validates the installed Lean version against the checked-in lean-toolchain pin.
- Runs relevant focused #print axioms files after their producer builds, delegating
  parsing to the repository's existing scripts/check_axioms.py (allowed:
  propext, Classical.choice, Quot.sound).
- Writes local logs and a machine-readable receipt under
  .verification/cp2-local/. **Dry-run never reports kernel_verified=true.**
- Does not trigger, rerun or otherwise consume GitHub Actions, and does not
  push anything.

The two new audit modules preserve causal bisection:
NodeChartCotangentNaturalityAudit imports the original residue source alone;
NodeDiscriminantLineAudit imports the finite divisor assembler **without** the
later CotangentBoundaryDiscriminant. The existing NodeDiscriminantAudit continues
to check that later consumer after its producer is compiled.

The only locally completed tests are the Python gate's 5 fixture tests
(dry-run fail-closed behavior, missing import, forbidden proof escape, no Lean,
timeout bounds) and a 1-second real subprocess-group timeout check.
These do not establish any CP2 theorem.

**Next mathematical path after the first verified build:** repair the earliest
Lean error before adding new CP2 lemmas; then complete the full étale nodal
overlap/conormal determinant comparison, global discriminant gluing, canonical
Mumford comparison section, and Quillen/Deligne metric normalization.
