# Checked fixed-presentation conormal differential refinement

The accepted result proves the actual sheaf factor identity and full cotangent injection map square for the fixed original presentation, with original-generator normalization, map extensionality, scalar-extension refinement composition and comparison with the full actual ambient differential.

## Verification

The 136-source closure was independently reviewed on Lean 4.28.0 / Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. This publication adds six exact checked source files; all 130 existing prerequisites match their remote source bytes. No existing source is modified, including the restored canonical-generator API and canonical-owner facades.

AUDIT.log is the exact accepted compiler output: 17 declarations use only propext, Classical.choice and Quot.sound; six complete types print without elision or print failure. CHECKED_SOURCES.json is a derived path-free summary binding the original manifest hash, complete source/import closure, accepted receipts/log hashes and artifact hashes. Compiled artifacts and failed source candidates are not included.

Default invocation limits are 200000 heartbeats, 20000 synthesis heartbeats, 180 seconds, 6500 MiB and one thread, with original published local caps preserved. The manifest retains the existing explicit 800000-heartbeat override for the generic doubleExtendAdjunctionAsModules dependency and does not relabel earlier failures as successes. This is focused local verification, not a full-branch build or a GitHub CI pass.

## Remaining scope

Comparison across different projective charts and assembled adjunction/refinement equality remain open. Global kappa, canonical Arakelov area, theta descent and full arithmetic Riemann-Roch are not established. This independent geometry result does not include or retry the separately blocked two-point determinant/norm package, pending Omega-factor candidates or a final same-presentation composition theorem.
