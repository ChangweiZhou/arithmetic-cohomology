# Genuine continuum rows: scale and Gamma quotient

The existing `ForwardKroneckerGammaFactor` and `ForwardKroneckerGeneralContinuumScaling` producers now pass with one ordinary seven-report audit. All reports use only `propext`, `Classical.choice`, `Quot.sound`; every source was checked under the unchanged 180-second/6500-MiB limits.

For the original kernel `(1 / (m^2+x^2))^p`, `actualRealRowKernel_integral_scaled` proves that its integral over the real line is `m^(1-2*p) * (sqrt(pi)*Gamma(p-1/2)/Gamma(p))` for every `m>0`, `p>1/2`. It reuses the checked genuinely integrable unit-row Gamma/Gaussian integral and the actual coordinate substitution `x=m*u`. `actualRealRowKernel_halfIntegral_gammaFactor` derives the exact positive-half-line factor for `m>=1` from evenness and the real-line partition. These are values of the original integrals, without an assumed integral normalization.

The unchanged 40-line `ForwardKroneckerGammaFactor` also supplies `rowGammaFactor_one` and `rowGammaFactor_hasDerivAt_one`. The scaling/convergence consumer needs only its quotient definition; its derivative belongs to the subsequent original zeta/Gamma finite-part calculation and is not a supplied convergence premise. Its checked source SHA256 is `8b5925f2cf73a116b895f3c56d79273f29b1df03b5bf8d102247545cd3eaa51e`.

Only local API/normalization fixes were needed in the scaling source: redundant solved-goal removal, explicit real square power and exponent congruence, unit-power normalization, and the typed reflection formula already used for the checked row at one. All mathematical statements, hypotheses and imports are unchanged.

Immediate receiver: `originalSquareEpstein_integralRows_summable`, then `originalSquareEpsteinKernel_summable` and the original lattice-to-row decomposition. This supplies the continuum part alongside the checked residual majorant; it does not itself establish the entire lattice convergence, regularized-zeta equality or determinant value.

Source pin: `4dcd41f662eb564dee96e4269eb6ebd68789b8ff`. Final scaling/audit capture: session 72926, 2026-10-14 05:27:04 UTC; the unchanged Gamma producer was retained from session 50660. Detailed setup, source and artifact evidence stays local.
