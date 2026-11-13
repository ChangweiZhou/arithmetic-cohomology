# Checked actual complex-point insertion

Verified 17 October 2026 with Lean 4.28.0. This is a focused local compilation and external axiom/type audit, not a full-branch build or a GitHub CI pass.

## Constructed result

For a projective flat relative curve C over a number field, an embedding σ into ℂ, a complex rational point p, and a locally rank-one module N on the complex fibre, the endpoint constructs a complex-linear equivalence

    pointLambda(C, σ, twistDown(p, N)) ⊗ℂ GeometricComplexPointFibre(N, p)
      ≃ pointLambda(C, σ, N).

Cohomology is the original sheaf Ext cohomology with its structural complex action. The restriction/inclusion/connecting maps, exactness, final surjectivity, quotient H0-to-geometric-point-fibre identification, rank-one/finiteness result, twist H0/H1 finite-dimensional instances, determinant insertion, and displayed tensor normalization are constructed. No desired insertion map or exact-row hypothesis is supplied to the geometric endpoint. Its remaining finiteness assumptions are exactly H0(N) and H1(N); the standard HasExt and EnoughInjectives instances, curve/point data, and local rank-one condition remain explicit. No arithmetic descent of N is required.

## Evidence and compatibility

The exact source and external audit are published with 22 axiom reports using only propext, Classical.choice, and Quot.sound, plus four explicit full-type checks. AXIOM_AUDIT.log is the exact compiler output; AXIOM_AUDIT.json records its parsed audit and endpoint types. CHECKED_SOURCES.json binds all 60 project-source hashes, the 59 unchanged prerequisites at the base commit, and the successful terminal, producer, and final-postcheck receipts. Six setup/build calls completed successfully; both producer output sets (28 files) were checked locally. Compiled outputs are intentionally not published.

The source's historical "Uncompiled preparation" header is preserved byte-for-byte to retain the identity of the checked source. That old status is superseded by this checked evidence. AlgebraicFibres and PullbackLocalFrames are not replaced: the compatibility check used the existing remote AlgebraicFibres bytes and the exact remote prerequisite closure.

## Open gaps

This result does not establish determinant-metric isometry or its analytic norm identity. Two-point coherence, iterative Cartier geometry, the general seed-finiteness theorem, theta comparison, and global arithmetic Riemann–Roch remain unfinished. The tensor normalization here is algebraic and does not supply those missing analytic or global results.
