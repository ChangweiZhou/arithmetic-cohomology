# Checked original general Epstein series-to-row-expression identity

For arbitrary real a, b>0 and real s>1, the independently defined original Z² Epstein series now equals originalGeneralEllipticKroneckerRowExpression a b s. This is the literal quadratic sum with simultaneous-negation Fubini, the actual shifted integer rows, the full zero-row factor 2, the original positive-row remainder and the exact b-dependent Gamma/zeta continuum term. No equality to the row expression is assumed as a premise.

## Exact original objects and validation

The three existing definitions originalScaledKroneckerPoleTerm, originalIntegerSpectralRemainder and originalGeneralEllipticKroneckerRowExpression are copied byte-for-byte with their original documentation. The original theorem statement and hypotheses are unchanged. Its proof uses the independently checked full-lattice row split, residual and continuum summability, and the checked zero/continuum zeta identities. The only proof-text repairs explicitly unfold the existing frequency definition and normalize Nat casts, then preserve real-tsum casts until the accepted zeta rewrites instead of distributing them prematurely.

Session 52658 checked the producer and one ordinary axiom audit, terminal exit 0 on 2026-10-15 at 04:13:45 UTC. The audit uses only propext, Classical.choice and Quot.sound. Lean is 4.28.0 and Mathlib is pinned to 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Each source used its genuine own-header no-build setup and exact qualified imports with 180-second, 6500-MiB and one-thread caps. The first failed source attempt stopped before its audit and is preserved.

- [Source-bound receipt](../../verification/jorgenson-general-period-row-expression-20261015/receipt.json)
- [Audit output](../../verification/jorgenson-general-period-row-expression-20261015/audit.log)
- [Checked core](../../RequestProject/Jorgenson/ForwardOriginalGeneralEpsteinRowExpressionCore.lean)

## Compatibility and remaining scope

Four original owner modules now import the checked core and remove only their moved declaration. They retain every original import and unmoved byte, plus an explicit uncompiled-facade notice. These broad compatibility modules have not been compiled. No new unchecked proof body is added to them.

This proves the original row-expression identity in the real convergence region. It does not prove the first Kronecker limit, general eta finite part, any new analytic continuation, the auxiliary eta derivative, derivative transfer or the raw determinant. The specific previously checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity retains its prior checked status; the remaining original-Epstein/eta continuation joins remain unvalidated. Raw 4π²/b² spectrum and actual b^s scaling are unchanged. No whole-branch build is claimed.
