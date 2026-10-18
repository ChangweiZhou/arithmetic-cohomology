# Actual two-sided circle Fourier realization for Wentworth §3

This is a concrete geometric-boundary milestone toward the jump-operator gate G3 in the bosonization critical path. It constructs the universal circle multiplier |V| from actual circle L² and its complete Fourier basis. It does not construct the exterior Dirichlet-to-Neumann operator of a punctured compact Riemann surface.

Primary source: Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, §3, p.343, https://www.math.umd.edu/~raw/papers/bose.pdf. The source PDF SHA256 is 9ecdb5a35ddfbf532fe141d54500c197d59cd7914baeb79e37d520efba4645ae.

## Constructed objects and proved statements

- `H` is genuine Mathlib `Lp ℂ 2` on `AddCircle (2π)` with probability Haar measure dθ/(2π). The coefficient transform is the actual two-sided Fourier Hilbert-basis isometry, and its coefficients equal the Fourier integrals. It is not an assigned norm on a raw sequence subtype.
- All integer frequencies are present. Positive and negative n have the same |n| eigenvalue, and zero is represented once.
- `angular_volume_eq` and `arcLength_eq` explicitly record dθ = 2π·Haar and ds = 2πε·Haar for radius ε ≥ 0. These factors must be retained in future determinant/length comparisons.
- `absDDomain` consists exactly of f for which (|n| a_n) lies in ℓ². The operator `absD` is constructed on this maximal domain by the inverse Fourier transform of the weighted coefficients.
- `absD_energy_hasSum` identifies the actual boundary pairing Re⟨f,|V|f⟩ with the convergent sum Σ|n||a_n|². Its nonnegativity is proved, with no Green-positivity hypothesis.
- `absDGraph_closed` and `absDGraph_iff` prove that the closed coefficient relation is exactly the graph of the constructed operator. `absDDomain_dense` uses completeness of the genuine two-sided circle Fourier basis.
- `absD_eq_zero_iff` identifies the kernel with the constant boundary functions. Every output has vanishing zero Fourier coefficient.

The complex scalar convention is explicit. These results do not silently transfer the older real, one-sided mixed-Q inverse theorem to the full geometric circle. That transfer, and the geometric exterior DtN/Green identity producing Q, remain to be supplied.

## Verification scope

The accompanying machine-readable receipt binds exact successful source hashes, local Lean logs and the direct axiom audit. The environment is Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, matching the branch's toolchain and manifest. Checks are isolated direct-import checks, one Lean process, 6500 MB and 180 seconds per source, with default proof limits. No hosted CI or whole-repository build is claimed.

## Still open

- The punctured-surface harmonic extension, actual exterior DtN, Sobolev trace identification and outward-normal Green identity
- The full-circle trace ideal and determinant continuity required by Proposition 3.5 and Corollary 3.6
- The numerical jump determinant/length limit 1/2, BFK gluing, the Dirichlet disk determinant constant and Arakelov anomaly
- The resulting bosonization coefficient and global arithmetic DRR

In particular, positivity of the universal |V| multiplier is not the missing geometric positivity theorem for an arbitrary exterior DtN operator.
