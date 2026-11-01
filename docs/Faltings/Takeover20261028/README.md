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

## Complete-intersection milestone

The subsequent theorem `traceDual_eq_jacobian_inv_of_completeIntersection`
derives the special-fibre primitivity input from the actual square polynomial
presentation. The new coefficient-base-change kernel follows from tensor right
exactness. The original difference matrix specializes to an Artinian fibre;
the checked Koszul/socle lemma gives diagonal injectivity. The actual uniformizer
quotient is a finite algebra over the DVR residue field, hence Artinian. Its
injectivity proves primitivity, which feeds the previously checked Tate assembly.

All seven additional whole source files pass with default limits. The importing
audit requests nine named recursive axiom receipts, including the new final
public theorem; all nine use only standard Lean axioms. See
`complete-intersection-receipt.json` for exact hashes and evidence. The final
signature has no supplied fibre-primitivity or trace-dual identity hypothesis.
It still explicitly requires an actual square CI presentation, generic span
and nonzero Jacobian.

This closes the special-fibre algebra input. Identifying the original horizontal
prime's `omegaAdj(E)|E` sections with this Jacobian residue lattice, through
actual LCI chart presentations, local residue frames and localization/gluing,
remains open. Its determinant scalar norm, residue-metric endpoint rewiring,
connectedness and coherent final Faltings RR build also remain open.
