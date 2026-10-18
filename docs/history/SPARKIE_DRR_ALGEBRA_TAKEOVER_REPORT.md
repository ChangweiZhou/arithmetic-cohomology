# S5C DRR algebra takeover

Status: **accepted for the S5C algebraic Picard-class scope**. All 29 local modules in the
complete DRR import closure passed on 2026-10-02 at 22:25:15 UTC. The final result is
recorded in `verification/drr-algebra/CHECKS.json`.

## Exact starting state

- Repository: `ChangweiZhou/arithmetic-cohomology`
- Starting branch: `claude/dazzling-hypatia-rr4nof`
- Exact starting commit: `eba691eab19a72d7196d33d5c8ca0d1f8f65f142`
- Exact starting tree: `6da6ea8f8f82f18833f5807cb8db465bb6c74a16`
- Continuation: `iteration-9-sparkie-drr-algebra`
- The remote source head still matched the requested commit on admission. All 982 tracked
  blobs were materialized and checked against their Git object hashes. The exact signed
  starting commit was reconstructed and its SHA-1 verified. No restart from main or S5A.

The frozen constitution and all four requested audit documents were read. Source, rather
than commit prose, was used to establish the available APIs. All nine original DRR modules
have freshly compiled in this continuation against the unchanged pinned toolchain.

## Implementation

`RequestProject/DRR/SteinitzDual.lean`:

- Proves injectivity of the canonical fraction-field chart and its dual chart.
- Extends the actual finite dual-basis reconstruction formula to the fraction field.
- Proves that the dual chart spans and pairs integrally with the original lattice.
- Applies the existing `detIdeal_dual_mul`, then passes to the Picard group.
- `stClass_dual_mul` and `stClass_dual` compile for every finite projective module.
  No global basis of that projective module and no abstract classification is used.

`RequestProject/DRR/ReversedDual.lean`:

- Defines the ordinary negative-transpose differential `dualD`.
- Proves `lambdaClass_dual` using D1 on both terms and reversing their degrees.
- D2 compiles. No codifferent enters this construction.

`RequestProject/DRR/ProjectAdapter.lean`:

- Derives the determinant API's four kernel/cokernel conditions from the existing
  `ArithCoh.IsQuasiIso` bijections.
- Wraps `lambdaClass` as `modelLambdaClass` and derives independence from S4's comparison.
- Connects to `modDet` using the actual S4 `H0_equiv` and `H1_equiv`.
- Provides conditional `lambdaClass_eq_of_duality_qiso` and `modelLambdaClass_serre`.
- All adapter, model-independence, cohomology-compatibility, and conditional-duality
  endpoints compile and passed the final full-closure acceptance and endpoint audit.

`RequestProject/DRR/DualityRegressions.lean`:

- Zero-differential and rank-one class regressions.
- Definitional compatibility with the accepted integral `zRevD`.
- Direct rank-one sign test and generic negative-transpose matrix-entry formula.
- Non-diagonal integer matrix `[[2,3],[5,7]]` tests its two off-diagonal entries.
- Actual identity chain-map quasi-isomorphism endpoint test.
- All regressions compile, including the direct differential/sign tests.

## Convention audit

For standard cohomological degrees `0,1`, this reversed dual is `RHom(P,R)[-1]`.
The historical codifferent file calls it `[1]` in prose, but implements the same reversed
degrees and `φ ↦ -(φ ∘ d)`. Its accepted source is unchanged. The conditional geometric
input `RHom(P,R) ≃ Q[1]` shifts by `[-1]` to the exact two-term endpoint consumed here.

## Verification and limits

The dedicated collector builds the complete local import closure of every DRR module,
including the newly added endpoint audit. It uses the existing guarded single-compiler
runner and rejects historical S4 receipts as fresh S5C evidence.

- Source, recursive project imports, compiler, dependency pins, logs, and artifacts are
  hashed in `verification/drr-algebra/`.
- The complete 29-module DRR source closure passes the forbidden-token scan. A separate
  static scan of all 296 project proof sources also passes; that broader scan is not a
  whole-repository compilation.
- Fresh endpoint axiom checks in `AlgebraAudit.lean`: **23 requested, 23 observed, all passed**,
  including the five required principal endpoints and the direct sign regressions.
- Allowed dependencies are only `propext`, `Classical.choice`, and `Quot.sound` or subsets.
- A whole-repository build has not been run and is not claimed.
- The 29-module closure comprises 14 DRR modules and 15 shared project dependencies. Each
  dependency was freshly compiled before its final consumer, with source and artifact hashes
  checked. Historical S4 acceptance was not relabeled as S5C acceptance.
- All 9 pinned external dependency source trees match their pins and have no tracked changes.
  All 7,655 exported Mathlib artifacts were checked against the existing manifest; 1,083
  support-library artifacts were additionally hashed. This verifies external caches and
  does not claim a fresh Mathlib rebuild.
- New sources have three benign linter warnings: one unused projectivity hypothesis and two
  redundant simp arguments. There are no compilation errors.

All endpoints are class equalities in `Pic R`. No canonical determinant-line isomorphism,
geometric Serre/Grothendieck duality, Mumford normalization, principal-ideal recovery,
arithmetic-degree recovery, or full DRR theorem is claimed.

The next consumer's exact interface and remaining geometric obligations are in
`NEXT_DRR_GEOMETRIC_DUALITY_HANDOFF.md`.

## Exact verification identities

- Lean: `4.28.0`, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`
- Lean executable SHA-256:
  `3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf`
- Mathlib: `8f9d9cff6bd728b17a24e163c9402775d9e6a365`
- `lean-toolchain` SHA-256:
  `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028`
- `lake-manifest.json` SHA-256:
  `116c6ef00aa899fb38c08c5e4c92c0e434d0e7f9d574fcb5d4d42cc90ffb07cb`

`SOURCE_HASHES.json`, `DEPENDENCY_GRAPH.json`, `DEPENDENCY_PINS.json`,
`PINNED_ENVIRONMENT.json`, `ARTIFACT_HASHES.json`, and `COMPILE_RECEIPTS.json` contain the
exact source, dependency, compiler, log, and artifact identities. Every final compiler log
is packaged in `verification/drr-algebra/logs/`. `FINAL_MANIFEST.json` hashes the source,
reports, scripts, and packaged evidence; its own digest is supplied with the final handoff.

The original nine DRR modules and all accepted S4/codifferent source files remain unchanged.
The only new proof files are `SteinitzDual`, `ReversedDual`, `ProjectAdapter`,
`DualityRegressions`, and `AlgebraAudit`.
