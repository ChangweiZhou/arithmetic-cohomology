# Imported Fredholm and Gårding producers

The selected real/complex compact-operator engine and abstract real-Hilbert Gårding solvability proofs are now integrated and kernel-checked on our existing Lean 4.28 runtime. These replace substantial abstract proofs that would otherwise need to be rebuilt. The actual compact-curve differential remains the next analytic application.

## Sources and compatibility

The primary source is Alejandro Soto Franco's [EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE/tree/ae5e3390b889404f64f1a308f4934c72c60556d9), pinned at ae5e3390b889404f64f1a308f4934c72c60556d9. Its required compact eigenspace and Banach-alternative proofs come from the pinned Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e. Original sources, Apache-2.0 licenses, authors, exact source pins and modification notices are retained under `RequestProject/Archimedean/Imported/EllipticPDE/upstream` and `NOTICE.txt`.

No upstream project scripts were run and the shared Lean/Mathlib versions were not upgraded. Adaptations are narrow import/API/tactic changes and explicit old-version proofs for missing helper interfaces. Original analytic hypotheses are retained.

## What now works

Import `RequestProject.Archimedean.Imported.EllipticPDE.CompactOperator` for actual compact-operator theory over a real or complex Hilbert space. The package proves finite-dimensional nonzero eigenspaces and kernel of 1−K, closed range, compactness of the adjoint, and a genuine linear equivalence of the full cokernel with the adjoint kernel. It proves the Fredholm solvability alternative, injective/surjective dichotomy and the actual index-zero dimension equality. The cokernel is the actual quotient by the proved closed range, not a supplied finite model.

Import `RequestProject.Archimedean.Imported.EllipticPDE.GardingFiniteDimension` for the abstract Gårding application. It derives shifted coercivity via Lax–Milgram, constructs the compact perturbation, proves finite-dimensional weak solution space and closed range, and characterizes solvability by annihilation of the actual adjoint solution space. Its inputs are real Hilbert spaces, an actual continuous bilinear form, a continuous embedding, a proved Gårding inequality and proved compactness of that embedding. Closed range and solvability are conclusions.

Principal endpoints include `IsCompactOperator.fredholm_alternative`, `IsCompactOperator.fredholm_dichotomy`, `IsCompactOperator.finrank_coker_one_sub_eq_ker`, `EllipticPdes.GardingForm.isClosed_range_opA`, `EllipticPdes.GardingForm.solvable_iff_orthogonal_solSpaceStar`, and `EllipticPdes.GardingForm.finiteDimensional_solSpace`.

## Exact compact-curve boundary

The line-valued dbar operator can have nonzero index. It must not generally be identified with an index-zero Hilbert endomorphism 1−K. The intended application is through the graded self-adjoint block dbar+dbar* or degreewise Laplacians, retaining the separate graded kernels and cokernels.

We still must construct the actual degree-zero and degree-one L2 spaces and graph domains, prove closability, identify the formal adjoint, establish cutoff chart energy estimates and finite-chart compact embedding, then prove regularity of weak solutions. These are genuine geometric/analytic inputs; the imported abstract theorems do not supply them automatically. The next local identity is the compact-support equality integral(|∂x f|²+|∂y f|²)=4 integral(|localDbar f|²), for the already-fixed1/2 convention. Existing integration-by-parts and symmetric-second-derivative results support its proof.

The available upstream Euclidean Rellich result applies to scalar-real H01 on bounded measurable sets. It can serve cutoff-supported Re/Im chart coefficients after actual localization maps and estimates are proved. It imposes no global Dirichlet boundary condition on our compact curve.

Global algebraic/analytic bijectivity, genuine harmonic realization, spectral zeta regularization, Quillen norm normalization and compatibility with the original integral determinant maps remain open. The current actual H0 comparison is already proved injective and every-degree comparison is complex linear.

## Verification

All12 proof/audit modules in the full port passed focused Lean checks. The recorded20 principal axiom queries use only propext, Classical.choice and Quot.sound; four belong to the preceding published closed-range checkpoint, and16 are new here. Old results were reused without rerunning them. Exact accepted source hashes and per-module logs are included; failed intermediate attempts are not counted as passing batches. This does not claim a new full shared-tree build.
