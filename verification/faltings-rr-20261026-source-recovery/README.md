**SOURCE RECOVERY — CURRENT CONSOLIDATION UNCOMPILED / UNACCEPTED.**

# Missing-module source repair for the Claude RR consolidation

## Source-availability repair, not a blanket acceptance claim

The exact Claude consolidation inspected is `claude/gifted-allen-66nogn` at `812f716949d419cb927453c588b737dba2ed3d91`. Its four reported missing modules are recovered byte-for-byte:

- `FaltingsRRActualSignedFibreTensorMaps`
- `FaltingsRRActualHorizontalChartAvailability`
- `FaltingsRRFullCechCohomologyCompatibility`
- `FaltingsOrderedCohomologicalDeterminantFibre`

Their recursive missing-source dependencies require **48 additional source owners with historical compile-success evidence**. All 52 exact originals are in `historical-source/`; none was selected merely because it was the latest filename. Recovery metadata binds sources to historical successful receipts or acceptance records. Stale source-only comments in exact historical source bytes are preserved; consult RECOVERY_PROVENANCE for the historical check boundary.

Static import traversal verifies **462 existing selected project owners** at their exact Claude Git blobs, with **zero missing project imports** after adding this 52-source set. The 249 external Lean/Mathlib/library imports are enumerated, not rebuilt. This repairs source availability; it is **not a new Lean compilation, coherent current build, or final RR proof acceptance**.

## Safe application, no competing-owner overwrite

Extract this packet outside a checkout of the exact target commit. Run:

```sh
python install_sources.py --target /path/to/claude-checkout
python install_sources.py --target /path/to/claude-checkout --apply
```

The first command is read-only validation. The second checks the exact Git base, lakefile and all 462 existing selected owner hashes, verifies every recovered source hash, refuses any existing destination, then copies only missing sources to `rr/` or `RequestProject/` and appends the bare modules to the existing FaltingsRR roots. It never selects a replacement copy by basename/date, never renames module identities, never installs unfinished drafts, and never builds, commits or pushes. It deliberately rejects a later or locally modified selected-owner base; review and regenerate pins rather than bypass the checks. Six local installer unit tests cover dry-run behavior, changed owner/source rejection, collisions, unresolved imports and path escape.

The existing `rr/full.py` and `rr/resolve.py` use packet-regex/latest-path selection, which does not establish receipt-bound joint compatibility. They are left untouched. Exact original module names and private-owner identities are preserved by the recovery layout. The previously selected target sources remain unchanged.

## Evidence qualifications

Historical source-bound success does not transfer automatically to this consolidation. The horizontal-chart original has its own successful receipt, but binding to a later exact753 overlay artifact remains unresolved. The FullCech compatibility history includes import-only owner variants; those distinctions are retained in provenance. Some historical audits are named/full-type checks while others are whole-source receipts; no blanket stronger audit claim is made. No massive Mathlib rebuild, network configuration change or new proof development was performed.

## Separate unfinished recovery, not installed here

The user separately authorized recovery of the existing final/head drafts. That unfinished source chain is being packaged separately with its own owner-reconciliation inventory; it is not included in this source-availability repair and cannot be installed by this helper. The Faltings proof-development pause remains in force. Missing-source recovery does not resume hp or final RR proof development.

## Executed integration verification

The actual guarded CLI dry-run and `--apply` both exited0 on an isolated selected-source mirror of812f716 with its authentic signed Git commit object, exact lakefile and462 exact existing owners. Dry-run wrote nothing; apply installed52 sources, preserved all462 owners, and updated the library roots. A fresh scan of installed bytes found514 reachable project modules and zero missing project imports. The249 external package imports were not built. This is not a full repository checkout or Lean build; unrelated Git trees/parents were not materialized. INSTALL_TEST_RESULT records these limits.

## Exact per-file verification boundary

A source-bound exit-zero producer is not sufficient to assert completion of a separately required acceptance audit. In particular, some preserved records explicitly say `accepted:false` or `independent_audit_pending:true`. PER_FILE_VERIFICATION_STATUS retains those flags, and RECOVERY_PROVENANCE retains the source/hash/receipt context. None is silently relabeled fully accepted. All current consolidation files remain uncompiled/unaccepted source-recovery material, even when a historical source check or named audit exists. The user expressly authorized publishing these recovered dependencies with these distinctions; no combined-build claim is made.

The separately authorized [unfinished final/head recovery](../faltings-rr-20261026-uncompiled-recovery/README.md) is now available with its source-only archives and explicit unresolved owner choice. It remains outside this installer.
