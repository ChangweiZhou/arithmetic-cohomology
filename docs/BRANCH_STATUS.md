# DRR branch status

Updated 2026-10-12 for `codex/drr-branch`. Reviewed source snapshot:
[`28f4093c`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/28f4093c0fed4047114988d3a9dc822ef6f89c21).
This page is the branch's current navigation and proof-boundary summary;
dated reports remain historical evidence.

## Codex continuation, 2026-10-28

The new checked `DRR/ActualLineNormDefect.lean` derives the consumer scalar from
an actual complex-linear equivalence and actual source/target frames. Its
coefficient composition, frame-independent defect and all-vector norm
characterization have passed a source-bound kernel check and ordinary axiom
audit (nine reports, only the three standard axioms). See
[the current takeover ledger](CODEX_TAKEOVER_STATUS.md) and
`verification/codex-takeover-20261028/actual-line-defect/receipt.json`.
This closes the carrier/scalar transport interface only. The canonical
geometric DRR map and its actual Quillen/Deligne metrics remain open.

## Start here

1. [Canonical-divisor CP1 producer and exact missing arrows](DRR_CP1_CANONICAL_DIVISOR_ORIGINAL_S6_2026-10-11.md).
2. [Historical receipt boundary and first unverified CP2 stage](DRR_CP2_HASHED_VERIFICATION_FRONTIER_2026-10-11.md), followed by the [first-stage quotient proof repair](DRR_CP2_FIRST_UNIT_QUOTIENT_PROOF_2026-10-11.md).
3. [Fixed-section Noether bridge and scalar/sign correction](DRR_MUMFORD_SECTION_NOETHER_BRIDGE_2026-10-11.md).
4. [Frozen target](DRR_STAGE1_CONSTITUTION.md) and [CP1–CP6 dependency map](DRR_CRITICAL_PATH_2026-10-10.md). The latter's working-branch labels, CI status and next-step list are dated; use the newer reports above for this snapshot.

## Evidence boundary

- The CP2 provenance report records matching source/configuration hashes for six unchanged foundational modules against historical successful Lean 4.28 receipts. This is historical evidence for those bytes, not a fresh build or verification of downstream candidates.
- The four canonical-divisor implementation modules and their paired audits are explicitly source candidates without a successful pinned kernel/axiom receipt in their report. The constructed ratio depends on an effective canonical-divisor presentation; it is not the canonical general Mumford comparison.
- The new CP2 equation-unit/plane-adjunction chain is uncompiled in its reports. Its first new verification gate is `PrincipalConormalUnit`, then its audit and dependent modules in order.
- The fixed-section Noether bridge and counterexample audit are also source candidates. Numerical regressions and `#print axioms` commands do not themselves certify Lean proofs.

## Current critical path

1. Construct the native integral finite-norm map for the original quotient determinant lines; prove canonical-divisor choice independence and the genuine exponent-13 comparison `lambda(omega^2) ≃ lambda(O)^13`.
2. Compute finite local orders of that same canonical generic section, with original nodal/lci multiplicities and integral chart gluing. Existing local correction calculations do not identify the orders of a still-missing global section.
3. Instantiate integral local-global descent and identify the original determinant, Deligne and discriminant lines. Reuse the existing fixed-section ledger; its Noether comparison uses the inverse scalar and retains the infinite-place defect.
4. Finish arbitrary-line variation/coherence and the actual GAGA–Quillen–Deligne metric normalization. Full canonical metrized DRR remains open.

## Historical guides

[CURRENT_WORKFLOW](CURRENT_WORKFLOW.md) retains the October 2 sequencing snapshot.
The README's October 10 integration sections, earlier S3/S4/S6 status pages,
and the [degree-sign milestone](DRR_MUMFORD_DEGREE_SIGN_MILESTONE_2026-10-11.md)
are historical context. The later Noether-bridge note supersedes the
degree-sign note's proposed generic finite-sum implementation.

All Lean sources, audit files, receipts and dated reports are preserved.

## 2026-10-29 checked Deligne producer reuse

Full Deligne paper formalization — ACTIVE, §§1–11. The primary algebraic
proof lane is `codex/mumford-branch`; analytical sections/Jorgenson glue are
on `jorgenson/branch`. This DRR status records exact checked donors for
reuse and does not duplicate their source owners or restart outside-paper
standalone arithmetic DRR objectives.

- Mumford `5b54d4585`: explicit derived-category iso from the SAME native
  finite model to the SAME full ambient Cech complex, with exact hom identity;
  four ordinary/type reports and270 source/object owners.
- Mumford `77d9cca2e`: SAME-target derived model comparison triangle,
  uniqueness, identity and composition; six reports and271 owners.
- Mumford `049fba7a8`: actual sheaf tensor-unit naturality/iso square from
  sheafification; two reports and an exact five-owner closure.
- Mumford `b461513f2`: actual literal O/sheafTensor determinant carrier,
  negative-Cartier comparison from actual multiplication and nonacyclic
  insertion, native coefficient-induced lambda identity/composition/inverse,
  and constructed ordinary unit map/evaluation. Twenty-one ordinary/type
  reports,628 source/object owners,303 focused builds,269 validated reused
  groups,56 post-build-qualified leaves. An inherited cover elaboration
  repair retains all three statements and original helper proofs; exact
  diff/original failure are in its receipt.

The last receipt is `verification/codex-deligne-arithmetic-pairing-20261028`
on Mumford. Its source/object bindings must be matched before importing
into this DRR environment; it is not a fresh acceptance of this entire tree.
The ordinary unit covariance draft remains unaccepted/local. These native
ordinary maps do not yet identify the full normalized graded pairing/cube
or prove its actual intrinsic symmetry/associativity/disjoint-divisor and
cover/embedding/base-change coherence.

Independent constant12 Mumford remains required before9.9. Actual canonical
comparison and same-map metrics remain open; the arbitrary-f norm-defect
adapter cannot supply them. No smooth-fibre result is silently extended to
bad reduction. Full Deligne paper remains mandatory; only independent extra
DRR objectives beyond the paper are outside scope.

## Checked Deligne coefficient donor update (2026-10-29)

Mumford remote `ffbc637d2ef8b31c4c2f6028e0012a6f0a12e6b5` now produces
all-q≥2 vanishing for genuine quasicoherent coefficients on the original
arithmetic surface. Actual finite-free restriction frames produce finite
presentation/quasicoherence and hence the same vanishing, with locally
varying ranks allowed. `ArithmeticQuasicoherentAmplitude` and
`ArithmeticBundleAmplitude` have six clean ordinary/type reports and an
exact268-owner closure (two new default-limit owners,266 rechecked published
b461 owners). This is a checked donor inventory, not a DRR-tree import or
whole-branch acceptance. Match source/object closures before consumption.

Higher-rank coefficient vanishing is closed on that checked Mumford lane.
Actual cohomology finiteness/perfect-model/normalized RΓ determinant
attachment, intrinsic pairing/cube/descent, independent constant12 Mumford
and same-map metric comparison remain required paper gates. Full Deligne
paper formalization — ACTIVE; standalone DRR expansion beyond the paper
remains outside the authorized scope.
