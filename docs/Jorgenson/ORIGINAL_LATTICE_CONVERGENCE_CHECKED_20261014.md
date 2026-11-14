# Original square lattice: genuine convergence and row decomposition

The literal original kernel `(1 / (m²+n²))^s` is now proved summable over `ℤ × ℤ` for every real `s > 1`. This supplies genuine absolute convergence rather than relying on Lean’s totalized infinite-sum convention.

## Checked endpoints

- `originalSquareEpsteinKernel_summable`: actual two-dimensional lattice summability from existing real p-series, the checked original row residual majorant, and the checked Gamma/continuum scaling.
- `originalSquareEpsteinSeries_eq_realRows_unconditional`: the original Epstein series equals its zero-axis contribution plus twice the positive real-row decomposition, with no supplied `hsum` premise.
- `tsum_int_pair_even_split` and `originalSquareEpsteinSeries_eq_realRows`: the original integer-parity/Fubini and literal real-kernel identifications used by that result.

The accepted positive Fourier index and punctured-lattice equivalence are unchanged. The full-lattice origin contributes zero for `s > 1`; no extra mode is inserted or removed. The previously checked original eigenvalue normalization remains `4π²(m²+n²)`.

## Source correction and verification

Three previously unaccepted signatures contained unparenthesized additive `tsum` bodies. Lean parsed their second row summand outside the positive `m` binder, introducing an unintended auto-implicit index. The corrected signatures place both summands inside that same original `m : ℕ` row. This is an explicit statement/parser repair, not merely a tactic edit. The summability, parity and `s > 1` hypotheses were not weakened. Other changes are the missing official Real import and local cast, bound and inverse normalization.

The original lattice split, original row specialization, and final convergence producer passed in sessions 54184, 20007 and 79032 respectively. The final ordinary joint audit reports all eight declarations with only `propext`, `Classical.choice` and `Quot.sound`. Final audit terminal: 2026-10-14 06:06:23 UTC. Exact local source/configuration/artifact and captured-failure records are retained. Historical source comments saying “uncompiled” describe the original drafts; these three exact published producers are now checked.

## Immediate remaining connection

Next is `originalSquareEpsteinSeries_eq_rowExpression`, identifying this genuine sum with the existing Riemann-zeta/Gamma/actual-row expression on `s > 1`, followed by the original `squareRegularizedZeta` Dirichlet/Mellin attachment with its exact `4π²` factor. No analytic-continuation, determinant value, intrinsic form metric or canonical Quillen-map identification is claimed by this milestone.
