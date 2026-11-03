# Actual harmonic disk extension of arbitrary circle L² boundary data

Source context: Wentworth (2008), §3, Remark 3.2, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. This strengthens the already checked smooth disk DtN theorem and genuine weak H¹ boundary-domain identification by constructing an actual interior harmonic field for every boundary L² class.

## Original data and conventions

The input f is any element of complex L² on R/(2πZ) for probability Haar measure dθ/(2π). Both signs of the integer Fourier spectrum are retained. The physical disk radius ε is strictly positive. The field is a literal function on the Euclidean complex plane, not a supplied Dirichlet-to-Neumann operator or an assumed harmonic extension.

Its two holomorphic power series have coefficients c_n and conjugate(c_-n), respectively, for n≥0. Square summability gives the bound |c_n|≤||f||, so each series has convergence radius at least one. At z inside the radius-ε disk, the field is the first series evaluated at z/ε plus the conjugate of the second series evaluated there, minus c_0. The subtraction counts the constant term once.

## Proved attachment and boundary convergence

- The two actual series are analytic throughout the open unit disk. Their rescaled sum is genuinely Euclidean harmonic at every interior point of the physical disk.
- The actual field is the convergent pointwise sum of all signed geometric harmonic disk polynomials previously constructed.
- On every strictly interior concentric circle, a uniformly convergent continuous Fourier series agrees pointwise with that actual field. Its genuine L² class therefore agrees almost everywhere with the original field restriction.
- The derived coefficient of this interior trace at relative radius q=r/ε is c_n q^|n|.
- Parseval and a summable squared-coefficient bound prove strong L² convergence of the genuine interior traces to f as q approaches one from below. No smoothness or zero-average hypothesis on f is needed.

The proof retains normalized Haar measure throughout; the existing arclength identity records the factor 2πε when converting to physical boundary measure.

## Scope

This is the actual harmonic L² Dirichlet extension with proved radial boundary convergence. It does not yet assert an actual radial normal-derivative limit for arbitrary H¹ data or identify an exterior punctured compact-surface DtN operator. The exact weak H¹ domain equivalence and the smooth real disk DtN law remain available from earlier milestones. Compact-cap Green, compatible extension/gluing, harmonic continuation on the punctured surface, and bosonization determinant asymptotics remain further work.

## Focused verification

The accompanying receipt records exact successful local checks and dependency hashes. Nine additive Lean files include three direct audits covering fifteen endpoints, with only propext, Classical.choice and Quot.sound. Checks use pinned Lean 4.28.0 / Mathlib 8f9d9cff, one compiler process, 6500 MB and 180 seconds per source at default heartbeats. No whole-repository build or hosted CI is claimed.
