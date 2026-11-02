# Checked actual distinct-point kernel swap

Checked 18 October 2026 with Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. This is fresh bounded focused local compilation, not a full-branch build or a GitHub CI pass.

## Result and exact scope

`DistinctPointKernelSwap.swap` compares the literal iterated pullback/pushforward unit kernels `twistDown p (twistDown q N)` and `twistDown q (twistDown p N)`. Its geometric inputs are a scheme X over Spec(C), two actual distinct C-sections p and q of its structure map, and an arbitrary module sheaf N. The proof supplies the cross-restriction isomorphisms; it assumes neither a swap nor cross-restriction monomorphisms, and requires no local rank-one, smoothness, properness, or cohomological finiteness hypothesis. Both composite-inclusion triangles into N are proved for the literal original insertion arrows.

The supported quotient has zero sections on the complement of the closed point. The original kernel inclusion is therefore an isomorphism there. Open factorization and pullback composition transport this to the other point; the resulting cross-restriction isomorphisms instantiate the generic kernel swap.

## Evidence and reproducibility bounds

CHECKED_SOURCES.json records the complete eight-module project source closure, exact source and local compiled-artifact hashes, direct project imports, all eight successful compiler exits, timings, and compiler-log hashes. No compiled artifact is published. Six source modules are added byte-for-byte; the existing InsertionKernel and GeometricComplexSectionSupport dependencies are unchanged and match the checked source bytes and parent Git blobs. The branch toolchain and Mathlib pins match the checked environment.

Each module was checked using `timeout 180 lean -j1 -M6500 -DmaxHeartbeats=200000 -DsynthInstance.maxHeartbeats=20000`, with `-DmaxErrors=1` where recorded in the manifest, an isolated output directory, and the checked dependency artifacts. The endpoint took 42.25 seconds and its audit 7.85 seconds. AXIOM_AUDIT.log is the exact five-declaration compiler report: all five exports depend only on propext, Classical.choice, and Quot.sound. Independent review rechecked all eight source/artifact hashes, successful receipts and these axiom outputs. These records certify this focused closure only; they do not certify all existing branch sources or unrelated analytic imports.

## Remaining gaps

This completes the actual geometric kernel comparison needed for distinct-point interchange. The induced determinant-insertion comparison and equality of the two iterated pointDownNorm constructions with canonical Green fibre metrics remain open. No determinant/norm swap, canonical Faltings metric construction, divisor-presentation independence, theta comparison, or full arithmetic Riemann-Roch theorem is claimed. No unfinished two-point determinant wrapper is included.
