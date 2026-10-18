# Original finite model and shifted-dual coordinates

Three original producers and the ordinary six-endpoint audit pass in the pinned environment. Every report uses only `propext`, `Classical.choice` and `Quot.sound`. The 16-source closure reuses the already checked algebra/cochain families and one source-identical, Mathlib-only `GradedComplex` artifact family; no project prerequisite was rebuilt.

The original `FiniteProjectiveModel` record preserves finite projective (not necessarily free) terms, its actual comparison map, and its full kernel/cokernel quasi-isomorphism. Its integer-degree realization is termwise projective and K-projective. `finiteModelOriginalDifferential_coordinates` recovers the same original differential, and `finiteModelShiftedDual_d_eq_dualD` computes the literal shifted-dual differential as the negative transpose, including its integral sign.

The record and integer-degree realization bodies were extracted verbatim. The existing shifted-dual producer changes only its imports. `ProjectiveModel` and `S3BProjectiveComparison` retain all original public imports and remaining declarations as atomic compatibility facades; those two broad facades were not compiled.

This checks the representation and dual coordinates of a supplied original finite-projective model. Construction of that model for the original curve, geometric residue-trace quasi-isomorphisms, actual trace/inverse homotopies and the analytic Serre/GAGA attachment remain separate. Detailed provenance and execution evidence stay local.
