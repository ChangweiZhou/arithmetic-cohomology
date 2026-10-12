# DRR CP2: SHA256-certified historical boundary, October 11, 2026

This is a **provenance checkpoint**, not a new Lean theorem or a new kernel
build. The \`codex/drr-branch\` now has a large CP2 proof chain; it must not
be called verified merely because its algebraic Python regressions pass.

## What was actually checked against existing Lean 4.28 receipts

Three independently published receipts reported successful Lean builds and
standard axioms \`propext, Quot.sound, Classical.choice\`:
\`DRR_MUMFORD_GEOMETRIC_CONTINUATION_2026-10-09.verification.json\`,
\`DRR_MUMFORD_GEOMETRIC_ASSEMBLY_2026-10-09.verification.json\`,
and \`DRR_MUMFORD_GEOMETRIC_COMPARISON_2026-10-09.verification.json\`.

Their \`lean-toolchain\`, \`lakefile.toml\`, and \`lake-manifest.json\` hashes
were compared to the current branch and **all nine checks matched**.

The following SIX current sources were checked by recomputing their full
SHA256 from the current GitHub file contents and comparing with the
corresponding historical receipt's \`local_import_closure_hashes\`:

| Original file | Current SHA256, equal to historical receipt |
| --- | --- |
| \`Mumford/NodeCotangentDefect.lean\` | \`9bfe73b0f5caa0e57481188ee072236ff4870a65043251dd4bf5b0110c42ad5b\` |
| \`Mumford/PlaneSmoothResidue.lean\` | \`f85d533330327794e1b575e48e7a627678abedde310aea7c6dbb0187abf4fca7\` |
| \`Mumford/PlaneResidueNaturality.lean\` | \`85909168d684acf2a7936ef8d314688d0f85216cddc15ad4a7151bc2607e9715\` |
| \`Mumford/PrincipalConormalFrame.lean\` | \`de94bba359941ac91f7ab667c4185e4fd1315e2d8d61caf53e2b943d6d41af41\` |
| \`Mumford/PlaneAdjunctionIsomorphism.lean\` | \`cc5e7c150fc933d546ab4acb27b4dd720188222b3e00cb37daddf2bb39e1e79e\` |
| \`Mumford/PlaneAdjunctionBaseChange.lean\` | \`bde116a821b7b031f53d53ea4b36465109e15d115d45b63deb29d62e473641a4\` |

The table names are under \`RequestProject/Mumford/\`. The receipts
establish **historical** checking of exactly these unchanged bytes, not a
new compiler run. The current new plane CP2 chain does NOT inherit this
claim.

## First genuinely unverified module

The dedicated plane gate runs in dependency order. Its first newly written
unverified stage is:

    RequestProject.Mumford.PrincipalConormalUnit

Followed by \`PrincipalConormalNormalDualUnit\`,
\`PlaneEquationUnitAdjunction\`, \`PlanePresentationUnitComparison\`,
\`PlaneSeparateAdjunctionTransport\`, \`PlaneSeparateAdjunctionTensor\`, and
\`PlaneSeparateAdjunctionTensorEquiv\`.

The dedicated new source-history check is:

    python3 scripts/verify_drr_cp2_receipt_frontier.py
    python3 -m pytest -q tests/test_verify_drr_cp2_receipt_frontier.py

The second command passed **6/6 local fixture tests**, including intentional
source/manifest/axiom-receipt corruption. It never reports a new Lean module
as checked. The current sandbox lacks Lean/Lake and .olean caches.

In a checkout with the pinned toolchain, the next ACTUAL Lean command is:

    python3 scripts/verify_drr_cp2.py --family plane --timeout 300

Resolve the first compiler error before adding more uncompiled CP2
theorems. Do not consume GitHub Actions minutes on broad workflows.

## Mathematics remaining

The formalized original affine conormal and plane-adjunction foundation
is now sharply separated from the **unverified** equation-unit comparison
chain. The full étale/lci chart-gluing and the original global Mumford
section with exact local discriminant orders remain open, as do true
Quillen/Deligne/Faltings metric normalization and the final arithmetic
degree identity.
