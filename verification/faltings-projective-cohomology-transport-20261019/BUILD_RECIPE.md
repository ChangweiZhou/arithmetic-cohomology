# Recorded isolated source-root/build recipe

Status: this is an unexecuted replay recipe, not a fresh build receipt. Acceptance refers to the original successful checked receipts and independent recursive acceptance identified in the provenance files.

## Required environment

Use Lean `leanprover/lean4:v4.28.0` and the exact retained official Mathlib/package artifact snapshot identified by `provenance/RUNTIME_AND_OFFICIAL_IMPORTS.json`. That file records 99 direct external imports and 388 corresponding official artifact facets, the complete inherited snapshot identity, the runtime pins and the original toolchain file. Mathlib's own Git revision is not independently recoverable from this retained checkout. The capsule alone therefore does not claim a clean-network reproducible build from a named Mathlib commit.

No official artifacts or project compiled artifacts are included. A replay first needs the pinned official snapshot, or a separately checked replacement. The original accepted sources and receipts do not depend on this recipe having been executed.

## Search roots and order

1. Make a new empty build directory outside the repository's canonical project build output. Set `CAPSULE` to this directory's absolute location, `BUILD` to the new empty build directory and `LEAN` to the pinned Lean executable.
2. Set `LEAN_PATH` to `BUILD`, followed only by the pinned official Mathlib and package library roots. Do not include the repository root, historical project build directories, any other `RequestProject` provider or previously compiled capsule outputs.
3. Work in `CAPSULE/source`. Use `SOURCE_INVENTORY.json`'s exact `build_order` list, which is topologically sorted and closes all `RequestProject` imports from the two endpoints.
4. For each module name, replace dots with slashes to obtain `rel`, verify the source SHA256 against the inventory, create the corresponding parent directory under `BUILD`, and execute the recorded per-owner limits:

   `timeout 180 "$LEAN" -j1 -M6500 -DmaxHeartbeats=200000 -DsynthInstance.maxHeartbeats=20000 -DmaxErrors=1 -o "$BUILD/$rel.olean" "$rel.lean"`

5. Preserve each fresh command, terminal status and complete log. Audit the resulting source/facet/receipt bindings before asserting that a new isolated replay passed. Do not treat existing outputs or a nonmatching historical receipt as success.
6. Audit sources are outside `source/`. Each of the 24 standalone sources imports only this same project closure. Re-run each in its own new output location using the same isolated project build root and the recorded official snapshot; check its complete types and standard-only axioms against the published audit index.

The six retained producer warnings are explicitly recorded. In particular, the two DerivedAdjunction unnecessary-simpa warnings are an admitted lint exception, not a clean-log claim. Earlier original strict failure flags remain unchanged. Exact audit source bytes and original commands are retained in each audit's terminal/capture files.
