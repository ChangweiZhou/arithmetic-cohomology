# Checked original general Epstein zero and continuum rows

On 2026-10-15, the exact ForwardOriginalGeneralEpsteinZetaRowsCore producer and its three-declaration audit passed bounded Lean 4.28.0 checks with Mathlib pinned to 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The audit uses only propext, Classical.choice and Quot.sound.

## Checked statements and normalization

For real s>1, the positive-n half of the original zero-transverse-index row is Riemann zeta(2s). The full two-sided zero row has an additional factor 2. For b>0, each actual positive transverse continuum row scales by b^(1-2s), and their positive-index sum is exactly b^(1-2s)*(rowGammaFactor(s)/2)*zeta(2s-1). The actual integrals, Gamma quotient and all b factors are retained; no convergence or eta-valued premise is introduced.

## Validation and exact extraction

Session 92394 checked one producer and one ordinary three-report audit, with source-bound terminal/output receipts. Each source used its genuine own-header no-build setup, qualified imports and caps of 180 seconds, 6500 MiB and one thread. A prior elaboration failure was stopped before its audit and preserved. The accepted repair adds exactly three explicit real-tsum annotations before coercion to complex numbers, leaving the proof bodies and mathematical hypotheses unchanged. The initial extraction also restored a missing coercion parenthesis and made the terminal push_cast/ring combination goal-safe.

The original ForwardEllipticOriginalEpsteinFirstLimit module is an explicitly uncompiled compatibility facade: it imports the checked core and removes only the three moved declarations. Every original import and every unmoved byte is preserved from parent dd09ffc4d5c0828bb56d2c388382454d5a3c284b. The remaining full row-expression and first-Kronecker-limit proofs are still uncompiled. No new unchecked proof body is added to that facade.

- [Compact source-bound receipt](../../verification/jorgenson-general-period-row-zeta-identification-20261015/receipt.json)
- [Audit output](../../verification/jorgenson-general-period-row-zeta-identification-20261015/audit.log)
- [Audit source](../../Verification/JorgensonGeneralPeriodZetaRowsAudit.lean)

## Remaining joins

These three row identities do not establish the full arbitrary-period row expression, eta finite part, zero derivative or raw determinant. The previously checked raw-to-area-one near-zero identity originalScalarZeta_eventuallyEq_scaledAreaAtZero retains its prior checked status. This gate proves no new analytic continuation. The remaining original general-Epstein/eta analytic-continuation joins are unvalidated, together with the actual arbitrary-period row/eta evaluation, auxiliary derivative and derivative transfer to the raw determinant b²|eta(a+i b)|⁴. The raw spectrum 4π²/b²*((n-a*m)²+(b*m)²) and actual b^s scaling are unchanged. No aggregate facade or whole-branch build is certified.
