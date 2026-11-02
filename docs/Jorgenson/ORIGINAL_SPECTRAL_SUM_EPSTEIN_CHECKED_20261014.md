# Original positive Fourier sum and Epstein lattice

`ForwardSquareEpsteinSpectralSumCore` and its ordinary audit now pass (three standard-only reports, unchanged 180-second/6500-MiB limits). The checked original endpoints are `originalSquareEpsteinSeries_eq_punctured`, `squareSpectrum_inversePower_eq_originalEpstein`, and `squareSpectrum_complexDirichlet_eq_real`.

For the original `PositiveIndex squareEigenvalue`, the real inverse-power sum equals `(4*pi^2)^(-s) * originalSquareEpsteinSeries s`. The complex Fourier power sum is the complex coercion of that real sum. The actual zero-frequency exclusion and literal 4*pi² eigenvalue normalization come from the checked original index core. Origin removal reuses Mathlib's support-subtype sum identity; no eta value or spectral equality is supplied as a hypothesis.

These are identities of Lean's **totalized sums**, retaining the original `s>1` signatures. They do not by themselves establish absolute convergence or identify a regularized spectral function. The next original producers are `originalSquareEpsteinKernel_summable`, the genuine lattice-to-row decomposition, and the existing `squareRegularizedZeta_eq_originalKroneckerRows`. The checked row residual majorant and genuine continuum integral are retained donors for that convergence step.

The three existing public names move atomically from `ForwardSquareEpsteinSpectralDirichletBridge` into the narrow core. The first two statements are unchanged; the third only makes its intended real inner sum explicit before complex coercion. Proof changes use the checked index and Mathlib sum/power APIs. The wide bridge retains every original public import and is **uncompiled**; its remaining regularized-zeta endpoints are not claimed checked.

Source pin: `814ac38290b2df604ba5557be1d13d7211667909`. Final producer/audit capture: session 43491, 2026-10-14 05:05:27 UTC. Detailed source, setup, artifact and movement records remain local.
