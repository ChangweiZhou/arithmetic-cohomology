# Isolated source mapping and unexecuted replay recipe

This recipe has not been executed for publication. The source acceptance comes from the actual historical successful receipts, three fresh coherent-chain producers, complete audits and final independent acceptance. A mapped source closure is not a fresh build receipt.

## Exact sources

1. Retain a checkout containing this capsule. For the 341 reused entries, verify against the fixed base commit named in SOURCE_INVENTORY.json, not a moving branch. The 16 this-capsule entries are immutable checked copies.
2. Create a new empty source directory and a different new empty build directory, outside the repository's canonical output. For each of the 357 inventory entries, read only repository_path, verify both source_sha256 and git_blob, and copy it to materialize_as below the new source directory. Reject any mismatch or duplicate target. Do not add any other RequestProject source root.
3. The resulting materialized source directory has exactly one current provider for every RequestProject import. In particular it uses the explicitly named 55ad DerivedTransport successor. Do not copy the old 21f4 source into the same materialized module path or use its artifacts as the current donor's outputs.

## Recorded runtime and build search roots

Use the retained Lean 4.28.0 runtime and official Mathlib/package snapshot pinned in provenance/RUNTIME_AND_OFFICIAL_IMPORTS.json. The manifest records 197 direct external imports and 788 matching artifact facets, including the separately classified Lean runtime supplements. The four QuasiCompact facets are explicitly qualified. A Mathlib Git revision is not independently recoverable, so a clean-network reproduction requires either that exact retained snapshot or a separately validated replacement.

Set LEAN_PATH to the new empty project build directory followed only by the pinned official Mathlib/package/Lean library roots. Set LEAN_SRC_PATH to the new source directory followed by the pinned official source roots. Never include a historical project build directory, the canonical repository RequestProject root, a second capsule provider, or an unrelated overlay.

A possible future replay works in the new source directory, follows SOURCE_INVENTORY.json's build_order, and for each module uses its slash-separated path with the recorded bounded limits:

    timeout 180 "$LEAN" -j1 -M6500 -DmaxHeartbeats=200000 -DsynthInstance.maxHeartbeats=20000 -DmaxErrors=1 -o "$BUILD/$rel.olean" "$rel.lean"

Create the target parent directories first and retain the exact command, source hash, terminal exit, output hash and entire log. Ordinary files may genuinely emit only .olean; module files have their own recorded facet requirements. Do not fabricate absent facets or claim old receipts certify new outputs. Inspect inherited warning admissions rather than asserting all source logs are clean.

The six included standalone audit sources import only this same project closure. Any future run must use its new isolated project build directory, preserve exact audit source and log bytes, check every complete type and standard-only axiom query, and validate the recorded full prints. The geometry-only five-term endpoint is a proof-valued def. An original validator-false capsule must remain false; a corrected admission is separate evidence.

## Actual context versus this recipe

The historical coherent view used accepted dependency artifact aliases, then freshly compiled the named transport donor and two unchanged consumers. Its actual selected artifact paths and origins are documented in provenance/ACTUAL_COHERENT_NAMESPACE.json and the unchanged combined-audit admission. The original input source was compiled explicitly from the isolated source cwd. Dependency .lean aliases were not installed or claimed. Nothing here asserts that all 357 sources were rebuilt together, that this unexecuted recipe passes, or that arbitrary historical canonical modules can be co-imported safely.

No compiled artifacts, official artifacts, unfinished proof variants or credentials are distributed.
