# Checked integral square-zero determinant scalar

The original `SquareZeroIntegralDeterminantScalar` producer and ordinary three-report audit passed under Lean 4.28.0 / pinned Mathlib on 2026-10-13. The audit reports only `propext`, `Classical.choice` and `Quot.sound`.

`baseChange_squareZero` and `baseChangeEquiv_one_add_shear` identify the literal generic-fibre map. `determinantScalar_one_add_squareZero` proves scalar one in the same `IntegralDeterminantData.basis`, without an integral free-basis assumption. The only proof repair expands matrix entries and normalizes the equivalence coercion; statements and hypotheses are unchanged.

The original source's candidate-status comment predates this focused check. The integral determinant algebra and original `SquareZeroDeterminantCore` facade were also checked in this restored runtime. This checkpoint does not compile the broader original two-order geometric specialization, prove either supported-row transport comparison, or supply the graded quotient-factor exchange and two-stage insertion equality.

Limits: 180 seconds per source, 6500 MiB virtual memory, one compiler thread. Both named checks passed; terminal 20:17:40 UTC. Round receipt SHA-256: `53ec843bc3334c207034bc0cf8b4bd98f8da6e05bef025257129cb4de265002e`.
