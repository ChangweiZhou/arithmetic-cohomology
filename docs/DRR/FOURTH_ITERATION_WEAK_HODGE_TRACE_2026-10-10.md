# Fourth DRR iteration: spectral weak-Hodge index and operator uniqueness

**Integrated verification update (2026-10-10):** These sources now pass the full Lean 4.28.0 build and originating-declaration kernel/axiom audit on local main. Receipts are in `verification/main-integration-20261010-round2/`. Draft-status statements below describe the branch handoff before integration; geometric heat-semigroup, operator-trace and Quillen comparison limitations remain.

**Date:** 2026-10-10  
**Branch:** `codex/drr-spectral-determinant-line-bridge-20261010`  
**Acceptance:** NEW SOURCE IS **DRAFT / NOT YET LEAN-KERNEL VERIFIED**. This document is a mathematical and exact-code handoff, not a compiler receipt.

## 1. Already checked, do not redo

The accepted `main` branch already supplies all of the following as genuine geometric/analytic producers:

- `ComplexFibreIntegratedAdjointCompact`: compact inclusion of the **original** global adjoint graph into the actual degree-one L² space.
- `ComplexFibreIntegratedFiniteWeakH1`: finite-dimensional actual harmonic degree-one graph kernel, closed-range orthogonal complement, weak L² H¹ quotient and literal cokernel. See `docs/DRR_ACTUAL_ADJOINT_FINITE_H1_2026-10-09.verification.json` for earlier focused Lean checks.
- `ComplexFibreIntegratedHarmonicOneMetric`: the actual quotient-to-harmonic and harmonic-to-orthogonal equivalences are linear isometries.
- `ComplexFibreIntegratedHarmonicKernel`: harmonic degree-zero graph kernel agrees isometrically with resolvent eigenspace at one.
- `ComplexFibreIntegratedHeatZeroModes`: the *published degree-zero spectral index* with Laplacian eigenvalue zero has cardinality equal to the actual harmonic H⁰ dimension, via the corresponding resolvent eigenbasis fibre.
- `ComplexFibreIntegratedHeatZetaContinuation`: actual degree-zero positive Dirichlet zeta continuation, zero-mode-corrected heat trace and its spectral control.

These are **separate** from the new full degree-one positive eigenbasis proposal in this branch. Do not relabel their historical receipts as proof of the new code.

## 2. Newly proposed actual degree-one spectral basis

The preceding source chain now comprises:

```text
PositiveOneSpan -> PositiveOneGram -> PositiveOneOrthonormal
 -> PositiveOneRangeBasis -> PositiveOneEigenbasis
 -> FullOneHilbertBasis + OneZeroEigenspace
 -> FullOneSpectrum
```

The actual closed densely defined operator is `T = complexFibreIntegratedDbarOperator`, with real eigenvalues `lambda_i = Re(mu_i)^(-1)-1` on the original degree-zero resolvent eigenbasis `v_i`.

The positive degree-one vectors are literally `T(v_i) / sqrt(lambda_i)`; their Gram orthogonality follows from the actual formal adjointness relation. Density in the closed original range comes from the previously checked graph-core theorem. The harmonic vectors come from a `stdOrthonormalBasis` of the **already proved finite** orthogonal complement of that range, not an assumed harmonic basis. The union is proposed to be an actual Hilbert basis of the original degree-one L² completion, with each element in the true domain-exact `T T* `eigenspace.

This chain must compile before its final endpoints may be called proved.

## 3. New weak-Hodge index ledger (real spectral series, not an operator trace)

`ComplexFibreIntegratedFullOneTraceLedger.lean` defines

```text
Theta1_spec(t) :=
  finrank_C(ker T*) + sum_{lambda_i>0} exp(-t lambda_i).
```

The actual `ComplexFibreIntegratedHeatZeroModes` theorem identifies the degree-zero zero-index cardinality with `finrank_C(ker T)`; the actual `ComplexFibreIntegratedWeakL2H1EquivOrthogonal` identifies `finrank_C(ker T*)` with the literal weak H¹ quotient.

The following new theorems are **proposed to the Lean kernel**:

- `complexFibreIntegratedFullOneSpectralTrace_positivePart`
- `complexFibreIntegratedFullOneSpectralTrace_zeroModeLedger`
- `complexFibreIntegratedFullOneSpectralTrace_sub_zero`
- `complexFibreIntegratedFullOneSpectralTrace_weakHodgeIndex`

The final expression is

```text
Theta1_spec(t) - Theta0_spec(t)
    = finrank_C(WeakL2H1) - finrank_C(HarmonicH0),     t > 0.
```

This is the **spectral-series** McKean-Singer cancellation from matched positive eigenvalues. It does **NOT** yet identify `Theta1_spec` with `Tr(exp(-t T T*))` on the actual unbounded degree-one Laplacian. Such identification requires construction/verification of the degree-one semigroup or an appropriate spectral functional calculus/semigroup uniqueness argument. The distinction matters for Quillen's actual analytic torsion.

## 4. New operator-uniqueness lemma

`ComplexFibreIntegratedFullOneOperatorUniqueness.lean` proposes:

- `complexFibreIntegratedFullOneBoundedOperator_ext`
- `complexFibreIntegratedFullOneBoundedFamily_ext`

These use Mathlib's `ContinuousLinearMap.ext_on` and the **actually constructed full Hilbert basis's** dense span. They show bounded operators agreeing on every genuine positive and zero eigenmode are equal everywhere. This permits a future comparison of the actual heat operator with an independently constructed diagonal heat semigroup, once both have been proved bounded and agree on the original TT* eigenvectors.

These are only uniqueness lemmas; no semigroup or heat equation is assumed.

## 5. Verification and CI boundary

The new source chain has no `sorry`, `admit` or explicit axiom escapes after stripping comments; source delimiters were inspected. Such textual checks do **not** constitute kernel checking.

Two exact-source audit targets now exist:

- Prefix: `ComplexFibreIntegratedPositiveOneCoreAudit.lean`, importing only the genuine dbar span and Gram modules.
- Full: `ComplexFibreIntegratedPositiveOneAudit.lean`, importing the genuine full TT* eigenbasis, scalar spectral ledger, and bounded-operator uniqueness. It intentionally **does not** import the modeled-line `ConstructedSpectralMetricCandidate`; no geometric Quillen conclusion is being audited.

The pinned CI workflows are `.github/workflows/drr-positive-one-prefix.yml` and `.github/workflows/drr-positive-one.yml`. The main full workflow was narrowed to trigger on audit-source changes rather than every new proof file, with concurrency configured to cancel superseded future runs. Existing older CI jobs may remain running until their own completion; do not call them passed.

**At the time of this handoff, successful new Lean build receipts and standard-only axiom printouts have NOT been obtained.** The current dedicated prefix run is [GitHub Actions 38071051615](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38071051615); the original full run is [38069206507](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38069206507). Check their real status/logs and fix compile errors in topological dependency order; no downstream endpoint may be accepted if a prefix source fails.

A separate `ConstructedSpectralMetricCandidate.lean` remains on this draft branch as a scalar-only model-line construction. It is **excluded from the operator proof gate**, does not construct the actual cohomological Quillen metric, and should not be claimed as a full anomaly calculation.

## 6. Substantive next proof

After the existing CI gate passes:

1. Construct a degree-one bounded heat semigroup for the literal closed self-adjoint `T T*`, with eigenaction `exp(-t lambda_i)` on every actual full-basis vector (harmonic eigenvalue zero).
2. Prove the degree-one heat operator is trace-class for `t>0`, using the already constructed positive-spectrum heat summability and independently verified finite harmonic multiplicity.
3. Identify that operator's trace with `Theta1_spec(t)`, then use the proved weak-Hodge index identity and accepted degree-zero Mellin continuation to obtain the positive degree-one zeta/determinant comparison, with both zero-mode corrections explicit.
4. Keep geometric GAGA/coherent determinant transport, Quillen and Bott--Chern normalization, and global integral Mumford isomorphism **separate**. None follows automatically from matching spectral sums.

The upstream `main` history advanced meanwhile with separately checked Wentworth Fourier work. That does not discharge the above spectral or arithmetic DRR gaps. Do not force merge unverified new code into `main`.
