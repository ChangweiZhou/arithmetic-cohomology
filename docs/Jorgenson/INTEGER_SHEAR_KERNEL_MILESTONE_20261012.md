# Checked full theta factorization for every integral half-shear

Date: 2026-10-12. Baseline: `25568b92fd692cf30f9dfba79bff1ec5ed6825b3`.

## Result

`ArithCoh.Jorgenson.ForwardHumbert.integerShiftTheta_jacobi_factorization`
proves the complete, absolutely convergent two-dimensional theta identity
for every integer `r`, assuming only `0 < B.im` and `0 < D.im`.
The literal exponent is

```
pi * I * (B*m^2 + (-B+r)*m*n + ((B+D)/4)*n^2).
```

Its full sum equals `theta3(B)*theta3(D)` plus
`theta2(B)*theta2(D)` when `r` is even, and just the first product when
`r` is odd. Here theta3 is Mathlib's `jacobiTheta₂ 0`, and theta2 is
`exp(pi*I*Z/4) * jacobiTheta₂ (Z/2) Z`; the endpoint uses these actual
functions, not placeholders or a finite truncation.

The proof constructs absolute convergence, transports the entire sum
through the even/odd lattice equivalence, and applies Fubini before
using the odd-layer reflection. Thus cancellation of the full outer
sum is now justified for every integral shear, including negative ones.
No hypothesis assumes the desired factorization or summability.

## Kernel evidence

- Lean `4.28.0`; Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
- Five project modules compiled successfully; the complete project
  dependency closure is listed in the exact source manifest below.
- Nine endpoint checks and nine transitive axiom reports passed.
  Every report contains exactly `propext`, `Classical.choice`, `Quot.sound`.
- The `r = -3` and `r = 0` regression examples also passed.
- Final focused build and final direct audit both exited zero.
- Compilation used one exclusive Lean process, one thread, a 6500 MiB
  address-space cap, and a 180-second per-source wall limit.
- No protected source occurs in the five-module dependency closure.

Receipts:

1. [Exact source and configuration manifest](../../verification/jorgenson-integer-shear-20261012/source-manifest.json)
2. [Validation summary and proof boundary](../../verification/jorgenson-integer-shear-20261012/summary.json)
3. [Successful per-source compiler invocations](../../verification/jorgenson-integer-shear-20261012/compiler-invocations.jsonl)
4. [Focused build log](../../verification/jorgenson-integer-shear-20261012/build.log)
5. [Final checks, axiom reports and regressions](../../verification/jorgenson-integer-shear-20261012/audit.log)
6. [Replayable audit source](../../Verification/JorgensonIntegerShearAudit.lean)

The successful bytes were retained unchanged after compilation. Historical
draft/uncompiled comments in these five files are superseded by this
hash-pinned receipt. That exception does not extend to other branch files.
Earlier failed attempts are recorded in the summary and retained in the
recovery archive; they are not counted as successful checks.

## Remaining original-object obligations

This is an analytic theta-series milestone. It does not identify the
periods of the compact curve `y^2=(x^2-t)(1-x^2)(4-x^2)` with these
coordinates. The compactification, integral cut cycles, A-cycle involution,
period-integral comparison, and spin-characteristic transport remain open.

The paper's Theorem 3.13 uses arbitrary-genus irreducible degenerations
with matched nonseparating nodes, together with scalar and spin spectral
determinant comparisons. This genus-two identity alone does not prove
that recurrence, the sphere evaluation in Theorem 6.3, the geometric
Quillen/Faltings comparison, or the metrized Deligne isomorphism.

The existing corrections are unchanged: a separating node with a
nonvanishing limiting theta constant contributes no log-log term, and
the inverse-polarization error is reciprocal-logarithmic `O(1/T)`.

This receipt is not a full-branch build. The requested broader build is
still pending within the user's current exclusion of Parshin sources
and targets whose dependency closure reaches them.
