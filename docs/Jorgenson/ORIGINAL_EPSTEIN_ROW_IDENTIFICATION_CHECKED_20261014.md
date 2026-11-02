# Original square Epstein series equals its actual row expression

For every real `s > 1`, `originalSquareEpsteinSeries_eq_rowExpression` now proves that the literal original integer-lattice sum equals the existing expression built from Riemann zeta, the actual Gamma quotient, and the actual sum-minus-integral row residuals:

`E(s) = 2 ζ(2s) + rowGammaFactor(s) ζ(2s−1) + actualSquareKroneckerRemainder(s)`.

The proof uses the previously checked genuine lattice summability and row split. It identifies the zero-axis terms with the actual Riemann zeta Dirichlet series and the actual continuum integrals with the Gamma factor times `ζ(2s−1)`. There is no supplied Epstein identity, convergence assumption, free constant or eta-valued premise beyond `s > 1`.

## Atomic integration and checked scope

`ForwardKroneckerRowExpressionCore` moves exactly two existing public definitions, `originalKroneckerZetaPoleTerm` and `squareKroneckerRowExpression`, with their names and bodies unchanged. Both original Laurent/finite-part facades retain every old public import and import this core; the moved declarations are removed atomically to prevent duplicates. Those two wide facades remain **uncompiled**. The extraction avoids checking unrelated Laurent-limit proofs merely to access their literal definitions.

The exact core passed in session39475. The original row-identification producer and ordinary audit7 passed in session71184, final terminal2026-10-14 06:30:51 UTC. All seven reports use only standard axioms. Local repairs use the already accepted real bound/power/cast APIs, explicitly real inner sums, and parentheses around a local additive sum. The final assembly preserves whole sums while applying its previously proved identities. Historical draft comments do not override this precise checked scope. Source/configuration/artifact pins, movement comparison and captured diagnostics remain local.

## Next original receiver

The original positive Fourier index, sole excluded zero mode and exact eigenvalue factor `4π²` are unchanged. The next gate is the actual `squareRegularizedZeta` Dirichlet/Mellin attachment, yielding its equality with this independently constructed row expression on `s > 1`. Analytic continuation, the determinant value, intrinsic form metric and canonical Quillen-map identification remain further requirements.
