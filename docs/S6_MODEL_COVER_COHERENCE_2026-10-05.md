# S6: actual integral Serre map and model/cover coherence

2026-10-05 UTC. Extends `ccbc117b517ced5615a83a52d5554aa81a6ee8a1`.

**Full S6 remains open.** This checkpoint proves the actual line-level model and affine-cover comparison; geometric naturality in L and the normalization of the actual canonical map on P¹ still require completion and final endpoint audits.

## Checked endpoints

- `SERRE_lambda_chosen` is an actual integral linear equivalence between determinant lattices of the original finite arithmetic models. Its construction uses the proved inverse-direction geometric Serre map, ordinary dual evaluation and the integral acyclic-cone determinant. It is not a Picard-class substitute.
- `integralTwoTermDeterminantTransport_comp` proves composition of the actual integral transports. Identity and homotopy invariance are retained. Model comparisons and changes of generic-fibre coordinates satisfy the corresponding line-level coherence.
- The reversed-dual determinant adapter is natural for two-term quasi-isomorphisms. The sign is `(-1)` to the generic rank of the actual differential. The zero-differential, contractible and harmonic-plus-contractible projection regressions fix its normalization. This correction was made during unpublished adapter work; it does not invalidate the previously published cone-transport theorem.
- `arithmeticSerreGeometricModelTrace_comparison` and `arithmeticSerreGeometricModelInverse_comparison` compare the independently lifted original trace and its inverse on arbitrary finite models of the actual common Čech complex. The comparison is an actual chain homotopy, not a cohomological dimension argument or an assumed trace square.
- `arithmeticSerreLambdaGeometricOnModels_eq` identifies the determinant of that independently recomputed geometric inverse with the coherent model/coordinate family. `arithmeticSerreLambdaOnModels_chosen` recovers exactly `SERRE_lambda_chosen`.
- `arithmeticSerreGeometricInverseOnCovers` retains the finite terms and differential of arbitrary actual finite affine-cover models and has the required type `TwoTermHom (DRR.dualD M.d) N.d`. Its quasi-isomorphism and homotopy comparison to the original transported inverse are proved. `arithmeticSerreLambdaGeometricOnCovers_eq` identifies its determinant with the coherent cover/model/coordinate family. Source/target cover changes and the anchor specialization are proved.
- `arithmeticSerre_lambdaClass` remains the S5C Picard-class regression. The preceding published geometric trace/codifferent comparison is retained unchanged; it identifies the original evaluation with number-field trace and the existing compact/discrete codifferent duality.

These statements use the chosen embedding and its original geometric construction. They do not assert S7 embedding independence or a general theory of arbitrary unrelated resolution choices.

## Exact verification scope

There are 38 changed implementation modules and one new named audit module, each with a successful guarded focused receipt matching its current source, recursive project/toolchain inputs and emitted artifacts. The implementation closure contains 469 project sources. The audit's recursive input manifest includes its own source and the three toolchain/configuration files.

`ArithmeticSerreModelCoverCheckpointAudit.lean` checks the full types and prints the axiom closures of 24 named endpoints. Every closure is contained in `propext`, `Classical.choice`, and `Quot.sound`. The exact declaration list, source/receipt/log hashes and focused completion times are in [the checkpoint manifest](../verification/S6_MODEL_COVER_CHECKPOINT_2026-10-05.json). Corresponding receipts and logs are published under `verification/focused-runs/`.

This is a focused checked checkpoint, not a fresh full-repository build. Earlier full-build evidence belongs to its historical source revision. No uncompiled L-naturality, P¹ normalization or final canonical API drafts are included in this tranche.

## Remaining S6 gates

1. Finish geometric naturality for the original L morphisms needed downstream, through the original evaluation and trace maps.
2. Check P¹/O(n) normalization for the actual canonical geometric determinant map for every integer n, including n = −1; retain the identity/sign and specified X0/torsion regressions.
3. Complete the final canonical endpoint assembly and its named standard-axiom audits, then publish the completed S6 checkpoint.

No merge into main or post-S6 successor work is performed by this checkpoint.
