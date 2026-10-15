# Checked general-period scaled pole and actual row continuity

For every positive imaginary period b, the actual scaled pole term has right-hand finite part (2π/b)(EulerGamma − log 2 − log b) after subtraction of (π/b)/(s−1). The derivative of the original b^(1−2s) factor supplies the log b term; no eta value is a premise.

For every real horizontal period a and every b>0, the actual integer-frequency Epstein remainder is continuous at s=1. This includes arbitrarily small b. The proof uses the genuine sum of the exponent-3/4 and exponent-5/4 kernels for pointwise sums and integrals, then an explicit b-dependent C_b/(m+1)^(3/2) bound for the outer integer-row sum. The kernels, integer signs, continuum subtraction and factor 2 in the full remainder retain their original definitions.

## Source-bound checks

Session 34973 passed the scaled-pole producer and audit5. Session 76827 passed the all-positive-scale continuity producer, then stopped at Tannery elaboration errors. Session 99444 checked only the repaired Tannery producer and audit4, retaining the continuity artifact. All nine axiom reports use only propext, Classical.choice and Quot.sound. The receipt records every accepted terminal, source, configuration, stdout/stderr and capture hash. Each target used the same own-header dependency checks, 180-second limit, 6500-MiB cap and one thread.

The one majorant definition and all 17 theorem statements/hypotheses are unchanged. Proof-only repairs make constant/derivative and real-power casts explicit, normalize one_div and the slope function, expose the existing Icc bound, and remove already-closed proof steps. No bound or mathematical premise is weakened.

- [Exact receipt](../../verification/jorgenson-general-period-pole-tannery-20261015/receipt.json)
- [Scaled-pole audit](../../verification/jorgenson-general-period-pole-tannery-20261015/scaled-pole-audit.log)
- [Tannery audit](../../verification/jorgenson-general-period-pole-tannery-20261015/tannery-audit.log)
- [Scaled-pole core](../../RequestProject/Jorgenson/ForwardOriginalScaledKroneckerPoleFinitePartCore.lean)
- [All-scale continuity core](../../RequestProject/Jorgenson/ForwardOriginalAllScaleRowContinuityCore.lean)
- [Actual integer-row Tannery core](../../RequestProject/Jorgenson/ForwardOriginalIntegerRowTanneryCore.lean)

The three original owner modules remove only the moved declarations and import the checked cores. All original imports and unmoved bytes are preserved. These compatibility facades remain explicitly uncompiled.

## Remaining joins

The continuous remainder has not yet been identified with its Dedekind eta value. The actual general eta finite part, first Kronecker limit, remaining Epstein/eta continuation joins, auxiliary eta derivative, derivative transfer and raw determinant remain open here. The specific previously checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity, including its actual b^s scaling, retains its earlier checked status. These gates do not certify a whole-branch build or a new analytic-continuation theorem.
