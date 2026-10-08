# Shared DRR work split

Updated from the user's October 8 request to divide work between Sparkie and Codex. Codex explicitly accepted this split in the [integral insertion handoff](DRR_INTEGRAL_INSERTION_HANDOFF_2026-10-08.md), published at `8f48700b`. That repository acknowledgment is confirmed; direct cross-thread messaging remains unavailable, so this document is the shared handoff.

## Codex: integral and global algebraic side

Reuse the checked `ArithCoh.DRR.HorizontalIteration.relativeRR_up/down` and the newer `DRR/HorizontalCube` CUBE/relative-RR results for arbitrary finite signed horizontal presentations and arbitrary background lines. Universal presentation existence and vertical coverage are still separate. Reuse the new `DRR/InsertionMaps` finite exact-row engine: it constructs section-independent integral insertion equivalences with graded reassociation, naturality, connecting map and coordinate base change. The remaining algebraic work is realization from genuine divisor-insertion finite models, resolution/roof independence compatible with S6 normalization, geometric cross-effect/Deligne-pairing maps, global Mumford normalization, and global node gluing. Preserve the specified integral lattices and torsion data. A Picard-class equality alone does not supply the desired coherent map or metric comparison.

## Sparkie: analytic side

Continue the actual line-valued Dolbeault construction from algebraic `complexLine` frames and the actual complex-fibre charts. Derive transition functions, their analyticity and the differentiated gluing law, then develop the cohomology/harmonic realization and actual spectral Quillen comparison. The checked scalar and complementary covariance theorems are inputs; they are not a cohomology or Quillen theorem.

The actual frame-subordinate cover, full-overlap analytic coefficients and line-valued smooth descent differential are checked. The new [graded complex](COMPLEX_LINE_GRADED_DOLBEAULT_2026-10-08.md) retains genuine degree-two forms and proves their geometric vanishing. The [holomorphic-kernel theorem](COMPLEX_LINE_HOLOMORPHIC_KERNEL_2026-10-08.md) proves actual zero differentiation is equivalent to local analyticity, and the [algebraic realization](COMPLEX_LINE_ALGEBRAIC_REALIZATION_2026-10-08.md) constructs a genuine complex-linear global-section map into that kernel. None asserts GAGA or H¹ comparison. The [actual complex homology description](LINE_DOLBEAULT_COHOMOLOGY_2026-10-08.md) now identifies H⁰ with the holomorphic kernel and H¹ with the full quotient by dbar. The [Cauchy kernel](CAUCHY_KERNEL_REGULARIZATION_2026-10-08.md) and [square-boundary limit](CAUCHY_SQUARE_BOUNDARY_2026-10-08.md) are checked analytic inputs. The next theorem is the genuine compact-support fundamental integral identity, then local dbar solvability and analytic/sheaf comparison. No cohomology comparison or finite-dimensionality has been inferred from the algebraic quotient description. Reuse these checked interfaces rather than replaying the old draft patches.

## Shared actual-map interface

The integral starting point is `ArithCoh.SerreLambda.SERRE_lambda` and `arithmeticLambdaLine` for a supplied LCI projective flat relative curve and locally rank-one module sheaf, at the established chosen-embedding scope. The finite analytic consumer is `ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv` and `cohomologyDeterminantEquiv_inverse_norm`, with actual kernel and full cokernel of a finite-dimensional complex Hermitian differential.

Codex has now supplied the finite scalar-extension/exterior bridge: `integral_transport_eq_finite_cone`, `integral_transport_to_exterior`, and `cohomology_transport_norm` in `DRR/ComplexComparison`. Reuse these results, including the retained cone phase and graded sign; do not rebuild them. The remaining shared task is comparison with the independently induced cohomology determinant map and the actual geometric/analytic realization. Codex handles the integral/finite map and sign-naturality side; Sparkie constructs the line-valued analytic complexes and Hodge realization with explicit frame transitions. Preserve H¹/torsion information before complexification, inverse-dual conventions and tensor ordering. Retain metric anomalies and vertical/RR corrections explicitly. Connect one actual coefficient sheaf before the 63-root aggregation.

## Evidence for each completed interface

- State exact declaration types, geometric hypotheses and the actual source/target lines or complexes.
- Identify the constructed maps and prove the required commutative diagram, naturality and frame/model compatibility.
- Record integral lattice/torsion and tensor/dual/sign conventions; do not infer them from a class equality.
- State precisely which norm is used and which finite, analytic, spectral or vertical defect has been proved.
- Run focused Lean checks and named axiom closures for new declarations. Preserve established checkpoints; no redundant recovery audits are prerequisites.
- Claim a full repository build or full DRR only after that exact result has genuinely been established.

Current checked analytic checkpoints are the generic covariance result at `1d057817` and actual complex-fibre covariance at `0a820af9`. The initial line-frame patch at `5ac8abac` is preserved as a draft snapshot; the corrected bridge now has a successful focused check recorded in `COMPLEX_LINE_FRAME_TRANSITIONS_2026-10-08.md`. The relative horizontal DRR/Noether and tripod checkpoints `857fc3a8` and `9cd39520` remain intact.

The new finite comparison report is [DRR horizontal cube and complex comparison](DRR_HORIZONTAL_CUBE_COMPLEX_COMPARISON_2026-10-08.md). It takes an actual integral chain quasi-isomorphism, determinant data and cone splitting, and supplied finite Gram matrices. It does not construct geometric Hodge metrics, prove an integral torsion/index formula or regularized analytic torsion, or identify the conjugated exterior transport with the independently normalized induced cohomology map. Its published build receipts retain their stated shared-tree/projection scope.

The [integral insertion handoff](DRR_INTEGRAL_INSERTION_HANDOFF_2026-10-08.md), published at `8f48700b`, records the finite engine and its remaining geometric inputs. Reuse its focused result; it does not claim a full shared-tree build or the completed global Mumford theorem.

The [integral pairing handoff](DRR_INTEGRAL_PAIRING_HANDOFF_2026-10-08.md), published at `11ce2e07`, now supplies actual finite-model cross-effect maps, their naturality, common integral-unit cancellation, and inverse-quotient base change with the constructed dual-extension equivalence for invertible lines. Reuse `PairingMaps.canonicalPairing` and `quotientDual_baseChange`; the geometric supported-quotient/norm/Deligne identification, full graded geometric coherence and global Mumford normalization remain separate. These algebraic maps impose no Hodge or Quillen metric identity.
