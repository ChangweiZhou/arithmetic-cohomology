# Wentworth §3 — zero Fourier mode on the geometric DtN graph closure

The original geometric exterior Stokes theorem already proves `coeff (T v) 0 = 0` for every genuine smooth harmonic exterior input, without a mean-zero assumption on the boundary value. The new theorem transports this statement to the canonical closed graph by continuity of the original circle Haar-L² Fourier coefficient and graph density:

`coeff (T.closure v) 0 = 0`.

Consequently, the actual identity shift preserves the constant Fourier coefficient:

`coeff (v + T.closure v) 0 = coeff v 0`.

This is a nonconditional geometric conservation-law transport; it does not assume any abstract boundary Q, self-adjointness, geometric Robin solvability, or diagonal Fourier approximation. A focused recursive `#print axioms` consumer is included.

## Remaining shortest path

The next genuine geometric lemma is to show that the constant Fourier boundary mode occurs in the ORIGINAL DtN graph with zero normal, by using the existing globally smooth constant scalar, its vanishing Laplacian and original circle trace/normal. Only after that can one infer that all weak Robin defects have zero mean. The decisive remaining result is exclusion of those defects by elliptic graph-domain regularity for the actual exterior surface: `T.adjoint y = -y` implies `y ∈ T.closure.domain`. Closed shifted range already exists as a separate source candidate; none of this proves full range or the bosonization coefficient.

## Verification

Source-level proof candidate and explicit axiom audit only. This runtime has no installed Lean/lake or Mathlib cache, and no GitHub Actions jobs were triggered. The theorem sources are not claimed kernel-verified.