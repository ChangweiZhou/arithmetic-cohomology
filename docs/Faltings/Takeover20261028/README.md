# Faltings finite residue duality: Tate assembly milestone

Selected upstream source: Claude branch `claude/gifted-allen-66nogn` at
`5204d7c0fbc4143e9d1b5122273ab40ec4fa80bc` (2026-10-28).

Only four mutually compatible pure algebra modules are selected into the new
ordinary `FaltingsResidueDuality` Lean library. Lattice, Delta and Idempotent are
byte-identical to that upstream. Tate repairs scalar-tower rewrites, trace
integrality elaboration, the Submodule namespace and tensor/coercion rewrites.
The trace-integrality helper retains its DVR instance because integral closure
is needed. The main `traceDual_eq_jacobian_inv` statement is unchanged.

Each of the four whole source files compiled successfully with Lean 4.28,
`-j1` and default resource limits. No legacy 8,000,000-heartbeat lake options
were copied. All compiler invocations used the shared per-module serialization
wrapper. Existing unused-section-variable and deprecation warnings are retained
in the logs; they are not proof errors. Source hashes and exact results are in
the accompanying receipt.

## Mathematical boundary

The theorem proves the trace-dual/Jacobian equality over a DVR **given the
explicit special-fibre primitivity hypothesis hF**. It assembles the easy
inclusion, lattice reflexivity, generic diagonal-idempotent identity and DVR
cancellation. It does not yet derive hF from the complete-intersection
presentation. Actual special-fibre presentation and determinant injectivity are
the next proof step. This is not yet finite residue duality for the original
horizontal divisor, the adjunction scalar norm identity, or Riemann–Roch.

The latest approved FRR endpoint uses `omegaAdj C` with its chosen-chart residue
metric. The residue-metric rewiring, geometric LCI/global residue lattice
comparison, connectedness from geometric integrality and final coherent build
remain open. Older October 12/26 status documents are historical for this lane.
