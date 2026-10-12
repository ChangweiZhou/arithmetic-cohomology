# Wentworth: corrected Fourier H¹ graph-core reduction (source-only)

Branch: `codex/wentworth-branch`. Scope: Wentworth only, no new branch, no Lean/lake/CI compilation.

## Changes

- `ComplexFibreOriginalRealTraceAbsDGraphCore.lean`: original unweighted chart scalar witness and both signed real mode components, with proposed joint graph-density for the **model** `|D|`.
- `WentworthGeometricFourierCoreReduction.lean`: for each `v ∈ D(|D|) ∩ RealH`, the **actual** bounded geometric correction gives the maximal pair
  `(v, |D|v + Q_geom v)`.
  A proof reduces the reverse domain inclusion to the explicit predicate `complexFibreActualExteriorFourierLiftProperty`.
- Corresponding `*Audit.lean` files contain only future `#print axioms` requests.

These are source candidates; no Lean compilation or kernel check was run. Earlier proof checks do not automatically certify the new modules.

## What is now precisely isolated

Already represented: real L² trace-density source; original real smooth scalar Fourier value witnesses; dense Fourier **model** graph core; original geometric partial DtN; bounded real symmetric `Q_geom` from two-circle Wronskian/Parseval; one-sided inclusion of the actual minimal closed graph into the maximal Fourier+Q graph.

**Not proved by this iteration:** original compact-exterior harmonic lifts of the Fourier data with joint convergence of the true normals. The source-only `complexFibreActualExteriorFourierLiftProperty` is an explicit *unproved input*, not a result. Smooth scalar tests and their formal Fourier derivatives are not harmonic-exterior DtN eigenfunctions. To establish geometric essential self-adjointness/domain equality, prove the required original Robin solvability/adjoint -1 defect regularity or produce these harmonic lifts. A finite-mode lifting result plus a joint graph-density argument would be a preferable smaller geometric next step.

## Determinant and plumbing gates remain distinct

- Identify `E_R^{-1}` as the true bounded original exterior restriction inverse on the appropriate *complexified real* boundary domain and prove geometric jump remainder equality, **trace-class** convergence (operator norm alone is insufficient), and determinant/zero-mode/length factors giving `1/2`.
- Construct original BFK gluing for the Dirichlet boundary spectrum and the exact Euclidean Dirichlet disk zeta determinant.
- Construct actual A-period-normalized separating plumbing family (differentials, cycles, periods, local coefficient bounds), uniform Arakelov density/metric, and Polyakov–Alvarez boundary anomaly including `-1`.
- Only then instantiate `WentworthReverseProposition51.logQ_prop51_from_disk_jump_anomaly` and the genus constant recurrence. The existing D/J/A normalization algebra is a conditional consumer.

No paper-level bosonization theorem, Proposition 5.1, or full geometric operator core is claimed as proved.
