# Actual comparison injectivity and imported compact-operator theory

The actual algebraic-to-analytic comparison is now complex linear in every degree/open for independently constructed scalar actions. It is genuinely injective in degree zero. The first licensed compact-operator analytic engine has also been ported and checked on the existing Lean 4.28 environment.

## Genuine comparison result

For the actual projective flat arithmetic curve, complex embedding, smooth relative dimension-one generic fibre and locally rank-one L, `complexFibreOpenAlgebraicLineEvaluation_injective` proves injectivity on every algebraic open. Reducedness is derived from smoothness through standard étale polynomial charts, flat generic-fibre injection and reduced unramified field algebras. Nullstellensatz detects regular functions by actual complex points; local frames, affine refinement and sheaf separation detect the original sections. Reducedness and point detection are conclusions, not added hypotheses.

The literal degree-zero computation then proves `complexFibreAlgebraicAnalyticH0Map_injective`, its global form, and `complexFibreAlgebraicToDolbeaultH0_injective`. The original algebraic global-section realization into the actual dbar kernel is also injective. No surjectivity or GAGA assumption is used.

`continuousSheafCohomologyMap_natural` proves cohomology naturality from an actual commutative sheaf square. Actual scalar sheaf endomorphisms independently give the algebraic cohomology complex action. The genuine evaluation square makes `complexFibreAlgebraicAnalyticCohomologyLinearMap` complex linear in every degree/open, and likewise its global and Dolbeault H0/H1 realizations. Explicit retention theorems recover the earlier additive maps.

## Licensed code integrated now

The new `Imported/EllipticPDE/CompactClosedRange.lean` ports Alejandro Soto Franco's actual proofs from [EllipticPDE at ae5e3390](https://github.com/alejandro-soto-franco/EllipticPDE/blob/ae5e3390b889404f64f1a308f4934c72c60556d9/lean/EllipticPdes/Fredholm/CompactOperator.lean). Apache-2.0 text, original source and exact provenance are retained beside the port. Only the required import and two API spellings changed for Lean4.28; the shared toolchain was not upgraded.

For a genuine compact continuous linear operator K on a real or complex Hilbert space, the imported producer proves a positive lower bound for 1−K on the orthogonal complement of its kernel and derives closed range. It also proves range equals the orthogonal complement of the adjoint kernel and proves compactness of the adjoint. The compactness contradiction and Schauder argument are real proof bodies, not supplied conclusion fields.

The four principal imported endpoints are `IsCompactOperator.exists_pos_bound_on_orthogonal_ker`, `IsCompactOperator.isClosed_range_one_sub`, `ContinuousLinearMap.range_eq_orthogonal_ker_adjoint`, and `IsCompactOperator.adjoint`.

This is usable abstract analytic machinery. It does not assume that our curve's dbar is compact, and it does not yet identify the actual curve operator with 1−K or a Gårding operator. Finite-kernel/cokernel and the remaining Fredholm port are continuing separately; they are not claimed in this checkpoint.

## Critical path still open

Global GAGA bijectivity remains. The actual compact-curve Hodge step requires degree-zero/one L2 spaces, a genuine dbar domain or two-sided parametrix, actual compact embedding/error operators, and smooth regularity. The imported result removes the need to reprove its abstract closed-range argument, while these geometric and analytic adapters must still be constructed. A chart-dependent positive pairing alone is not the normalized Hodge or Quillen metric. Spectral regularization, determinant normalization and the map comparison with Codex's actual integral insertion remain explicit.

## Verification

Fourteen new source/audit files passed focused checks; all 33 recorded axiom queries use only propext, Classical.choice and Quot.sound. Accepted per-module results and exact hashes are in the JSON companion, with actual logs in the text companion. The failed first audit header and intermediate source adaptations are not counted as passing batches. No full shared-tree build is claimed for this new checkpoint.
